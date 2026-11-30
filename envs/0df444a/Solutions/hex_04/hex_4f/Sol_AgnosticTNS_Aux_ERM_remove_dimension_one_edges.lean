-- Prove2me | solution 1 for AgnosticTNS.Aux.ERM.remove_dimension_one_edges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:03:34.625763+00:00
-- url     : https://prove2.me/submissions/a05e4119-fc48-4bf3-a9b0-adc4edc0efb6

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi

namespace AgnosticTNS.Aux.ERMpf
open AgnosticTNS

variable {n : ℕ} {G G' : SimpleGraph (Fin n)}

noncomputable def ext (G G' : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) : G'.edgeSet → ℕ := by
  classical
  exact fun e => if h : e.1 ∈ G.edgeSet then w ⟨e.1, h⟩ else 1

lemma ext_pos (w : G.edgeSet → ℕ) (e : G'.edgeSet) (h : e.1 ∈ G.edgeSet) :
    ext G G' w e = w ⟨e.1, h⟩ := by
  classical
  unfold ext; rw [dif_pos h]

lemma ext_neg (w : G.edgeSet → ℕ) (e : G'.edgeSet) (h : e.1 ∉ G.edgeSet) :
    ext G G' w e = 1 := by
  classical
  unfold ext; rw [dif_neg h]

lemma mem_inc (hGG : G ≤ G') (v : Fin n) (e : G.incidenceSet v) : e.1 ∈ G'.incidenceSet v :=
  ⟨SimpleGraph.edgeSet_mono hGG e.2.1, e.2.2⟩

/-- the restriction map on global virtual index assignments -/
noncomputable def res (hGG : G ≤ G') (w : G.edgeSet → ℕ) (j : (e : G'.edgeSet) → Fin (ext G G' w e)) :
    (e : G.edgeSet) → Fin (w e) := fun e =>
  Fin.cast (ext_pos w ⟨e.1, SimpleGraph.edgeSet_mono hGG e.2⟩ e.2) (j ⟨e.1, SimpleGraph.edgeSet_mono hGG e.2⟩)

lemma res_bij (hGG : G ≤ G') (w : G.edgeSet → ℕ) : Function.Bijective (res hGG w) := by
  classical
  constructor
  · intro j1 j2 h
    funext e
    by_cases he : e.1 ∈ G.edgeSet
    · have := congrFun h ⟨e.1, he⟩
      simp only [res, Fin.ext_iff] at this
      exact Fin.ext this
    · have h1 := lt_of_lt_of_eq (j1 e).2 (ext_neg w e he)
      have h2 := lt_of_lt_of_eq (j2 e).2 (ext_neg w e he)
      exact Fin.ext (by omega)
  · intro j
    refine ⟨fun e => if he : e.1 ∈ G.edgeSet then Fin.cast (ext_pos w e he).symm (j ⟨e.1, he⟩)
      else ⟨0, by rw [ext_neg w e he]; omega⟩, ?_⟩
    funext e
    simp only [res]
    rw [dif_pos e.2]
    exact Fin.ext (by simp)

lemma tnState_eq {d : ℕ} (hGG : G ≤ G') (w : G.edgeSet → ℕ)
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) :
    tnState G' (ext G G' w) (fun v i jl => φ v i (fun e =>
      Fin.cast (ext_pos w ⟨e.1, G'.incidenceSet_subset v (mem_inc hGG v e)⟩
        (G.incidenceSet_subset v e.2)) (jl ⟨e.1, mem_inc hGG v e⟩))) = tnState G w φ := by
  classical
  funext i
  unfold tnState
  exact Fintype.sum_bijective (res hGG w) (res_bij hGG w) _ _ (fun j => rfl)



lemma tnState_back {d : ℕ} (hGG : G ≤ G') (w : G.edgeSet → ℕ)
    (φ' : (v : Fin n) → Fin d → ((e : G'.incidenceSet v) →
      Fin (ext G G' w ⟨e.1, G'.incidenceSet_subset v e.2⟩)) → ℂ) :
    ∃ φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ,
      tnState G w φ = tnState G' (ext G G' w) φ' := by
  classical
  refine ⟨fun v i k => φ' v i (fun e' =>
    if he : e'.1 ∈ G.edgeSet then
      Fin.cast (ext_pos w ⟨e'.1, G'.incidenceSet_subset v e'.2⟩ he).symm (k ⟨e'.1, he, e'.2.2⟩)
    else ⟨0, by rw [ext_neg w ⟨e'.1, G'.incidenceSet_subset v e'.2⟩ he]; omega⟩), ?_⟩
  funext i
  unfold tnState
  symm
  refine Fintype.sum_bijective (res hGG w) (res_bij hGG w) _ _ (fun j => ?_)
  apply Finset.prod_congr rfl
  intro v _
  congr 1
  funext e'
  by_cases he : e'.1 ∈ G.edgeSet
  · rw [dif_pos he]
    apply Fin.ext
    simp [res]
  · rw [dif_neg he]
    apply Fin.ext
    have := lt_of_lt_of_eq (j ⟨e'.1, G'.incidenceSet_subset v e'.2⟩).2
      (ext_neg w ⟨e'.1, G'.incidenceSet_subset v e'.2⟩ he)
    simp only
    omega

end AgnosticTNS.Aux.ERMpf

open AgnosticTNS AgnosticTNS.Aux.ERMpf in
theorem solution {n : ℕ} (d : ℕ) (G G' : SimpleGraph (Fin n)) (hGG : G ≤ G')
    (w : G.edgeSet → ℕ) (w' : G'.edgeSet → ℕ)
    (hw : ∀ (e : G'.edgeSet) (h : e.1 ∈ G.edgeSet), w' e = w ⟨e.1, h⟩)
    (h1 : ∀ e : G'.edgeSet, e.1 ∉ G.edgeSet → w' e = 1) :
    TNS d G w = TNS d G' w' := by
  classical
  have hw' : w' = ext G G' w := by
    funext e
    by_cases he : e.1 ∈ G.edgeSet
    · rw [ext_pos w e he, hw e he]
    · rw [ext_neg w e he, h1 e he]
  subst hw'
  ext ψ
  constructor
  · rintro ⟨⟨φ, rfl⟩, hn⟩
    exact ⟨⟨_, (tnState_eq hGG w φ).symm⟩, hn⟩
  · rintro ⟨⟨φ', rfl⟩, hn⟩
    obtain ⟨φ, hφ⟩ := tnState_back hGG w φ'
    exact ⟨⟨φ, hφ.symm⟩, hn⟩
