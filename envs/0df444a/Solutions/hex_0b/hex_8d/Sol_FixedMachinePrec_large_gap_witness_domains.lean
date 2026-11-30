-- Prove2me | solution 1 for FixedMachinePrec.large_gap_witness_domains
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-11-27T07:35:34.935382+00:00
-- url     : https://prove2.me/submissions/015e8a1b-0ee4-44fd-97e8-afa2b7492b5c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Theorems.hex_b6.hex_bc.Thm_FixedMachinePrec_localized_large_domain_certificates

open FixedMachinePrec


theorem solution {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank)
    (hf : ∃ S, IsFullSchedule prec m Finset.univ S) :
let F := family prec rank m (4*m+5)
    let C := family prec rank m (m+3)
    ∃ D : Finset (Finset (Fin N)), (m < N → Finset.univ ∈ D) ∧ D ⊆ F ∧
      ∀ W ∈ D, m < W.card → ∃ S marks, IsFullSchedule prec m W S ∧ marks ≠ [] ∧
        marks.Pairwise (· < ·) ∧ (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) ∧
        (∀ t ∈ marks, ∃ X ∈ C, slotsBetween S 0 t = W ∩ X) ∧
        ∀ A ∈ gaps S marks, A.Nonempty → (A ∈ D ∧ m < A.card ∧ A.card < W.card) ∨
          (A.card = m ∧ IsAntichainSet prec A) := by
  classical
  let F := family prec rank m
  have repr {k X} : X ∈ F k ↔ ∃ f : Formula N, f.Valid m ∧ f.leaves ≤ k ∧ f.eval prec rank = X := by simp [F,family]
  have mono {i j X} (h : X ∈ F i) (le : i ≤ j) : X ∈ F j := by
    obtain ⟨f,hv,hl,he⟩ := repr.mp h;exact repr.mpr ⟨f,hv,hl.trans le,he⟩
  have join {i j A B} (a : A ∈ F i) (b : B ∈ F j) : A ∪ B ∈ F (i+j) := by
    obtain ⟨f,hf,lf,rfl⟩ := repr.mp a; obtain ⟨g,hg,lg,rfl⟩ := repr.mp b
    exact repr.mpr ⟨.union f g,⟨hf,hg⟩,Nat.add_le_add lf lg,rfl⟩
  have meet {i j A B} (a : A ∈ F i) (b : B ∈ F j) : A ∩ B ∈ F (i+j) := by
    obtain ⟨f,hf,lf,rfl⟩ := repr.mp a; obtain ⟨g,hg,lg,rfl⟩ := repr.mp b
    exact repr.mpr ⟨.inter f g,⟨hf,hg⟩,Nat.add_le_add lf lg,rfl⟩
  have diff {i j A B} (a : A ∈ F i) (b : B ∈ F j) : A \ B ∈ F (i+j) := by
    obtain ⟨f,hf,lf,rfl⟩ := repr.mp a; obtain ⟨g,hg,lg,rfl⟩ := repr.mp b
    exact repr.mpr ⟨.inter f g.compl,⟨hf,hg⟩,Nat.add_le_add lf lg,by ext; simp [Formula.eval]⟩
  obtain ⟨D,root,parts,step⟩ := localized_large_domain_certificates m prec hm hp rank hr hf
  refine ⟨D,root,?_,?_⟩
  · intro V hv
    rcases parts V hv with rfl | ⟨Q,hq,P,hp,B,hb,L,rfl,low⟩
    · exact repr.mpr ⟨.atom .univ,trivial,show 1 ≤ 4*m+5 by omega,rfl⟩
    · have high := diff (meet hq hp) hb
      rcases low with ⟨X,hx,Y,hy,Z,hz,H,hh,rfl⟩ | h
      · exact mono (join high (diff (meet hx hy) (join hz hh))) (by omega)
      · exact mono (join high h) (by omega)
  · intro W hw hsize
    obtain ⟨s,ts,hs,hk,hi,hr,hcut,hgap⟩ := step W hw hsize
    refine ⟨s,ts,hs,hk,hi,hr,?_,hgap⟩
    intro t ht
    rcases hcut t ht with ⟨P,hp,H,hh,B,hb,eq⟩ | ⟨X,hx,eq⟩
    · exact ⟨_,mono (join hp (diff hh hb)) (by omega),eq⟩
    · exact ⟨_,mono hx (by omega),eq⟩
