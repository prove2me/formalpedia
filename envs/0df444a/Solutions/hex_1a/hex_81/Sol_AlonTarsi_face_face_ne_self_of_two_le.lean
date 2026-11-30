-- Prove2me | solution 1 for AlonTarsi.face_face_ne_self_of_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:15:54.484949+00:00
-- url     : https://prove2.me/submissions/99972f31-e308-4c59-b20f-53849c570283

module
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Definitions.hex_b9.hex_22.Def_AlonTarsiLib_PlanarSparse
public import Theorems.hex_9f.hex_75.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_SameBranch_trans
public import Theorems.hex_a7.hex_0f.Thm_LeanPool_K5MinorFreeChoosability_RIn_symm
public import Theorems.hex_dd.hex_57.Thm_LeanPool_K5MinorFreeChoosability_RIn_trans
public import Theorems.hex_da.hex_62.Thm_LeanPool_K5MinorFreeChoosability_facePerm_fst


set_option autoImplicit true
@[expose] public section
public section
open Finset Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability
open AlonTarsi
variable {V : Type*}
variable {H : SimpleGraph V} {σ : Perm H.Dart} (hσ : IsRotationSystem H σ)
include hσ
namespace AlonTarsi
theorem _root_.solution [Finite V]
    (hdeg : ∀ v u, H.Adj v u → 2 ≤ Nat.card {w // H.Adj v w})
    (d : H.Dart) : (σ * dartSymm H) ((σ * dartSymm H) d) ≠ d := by
  intro h
  set e := (σ * dartSymm H) d with he
  have h1 : e.fst = d.snd := facePerm_fst hσ d
  have h2 : e.snd = d.fst := by
    have := facePerm_fst hσ e
    rw [h] at this
    exact this.symm
  have hed : e = d.symm := SimpleGraph.Dart.ext_iff _ _ |>.2 (Prod.ext h1 h2)
  have hfix : σ d.symm = d.symm := by
    have : (σ * dartSymm H) d = σ d.symm := rfl
    rw [← this, ← he, hed]
  have hall : ∀ u (hu : H.Adj d.snd u), (⟨(d.snd, u), hu⟩ : H.Dart) = d.symm := by
    intro u hu
    exact ((hσ.sameCycle d.symm ⟨(d.snd, u), hu⟩ rfl).eq_of_left hfix).symm
  have hnt : Nontrivial {u // H.Adj d.snd u} :=
    Finite.one_lt_card_iff_nontrivial.1 (by have := hdeg d.snd d.fst d.adj.symm; omega)
  obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩, hne⟩ := hnt.exists_pair_ne
  have k1 := hall u hu
  have k2 := hall u' hu'
  apply hne
  have := congrArg (fun e : H.Dart => e.snd) (k1.trans k2.symm)
  exact Subtype.ext this
end AlonTarsi
