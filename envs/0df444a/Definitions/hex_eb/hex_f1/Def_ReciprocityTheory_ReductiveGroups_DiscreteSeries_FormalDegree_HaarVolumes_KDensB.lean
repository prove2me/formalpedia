-- Prove2me | Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:28:25.565046+00:00
-- url     : https://prove2.me/theorems/ebf1a196-ea00-5d9b-b700-a6cfc83cc4ac
-- title:
--   KDens B
-- statement:
--   Definitions and structural lemmas for KDens B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KDensB.lean

import Definitions.hex_d3.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
def kdPr (ε : Fin n → Bool) (s : Bool) (ij : {ab : Fin (kdC ε s) × Fin (kdC ε s) // ab.2 < ab.1}) :
    KPair ε :=
  ⟨(kdE ε s ij.1.1, kdE ε s ij.1.2), (kdE ε s).lt_iff_lt.2 ij.2, by rw [ε_kdE ε s, ε_kdE ε s]⟩
def kdCoS (ε : Fin n → Bool) (w : KCo ε) (s : Bool) : UCo (kdC ε s) :=
  (fun i => w.1 (kdE ε s i), fun ij => w.2 (kdPr ε s ij))
lemma kdE_surj' (ε : Fin n → Bool) (s : Bool) (a : Fin n) (h : ε a = s) : ∃ i, kdE ε s i = a := by
  subst h
  exact kdE_surj ε a
def kdIx (ε : Fin n → Bool) : Fin (pOf ε) ⊕ Fin (qOf ε) ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (kdE ε true) (kdE ε false)) (by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl ((kdE ε true).injective h)
      · have h1 := ε_kdE ε true i
        have h2 := ε_kdE ε false j
        have h' : kdE ε true i = kdE ε false j := h
        rw [h', h2] at h1; exact absurd h1 (by decide)
      · have h1 := ε_kdE ε false i
        have h2 := ε_kdE ε true j
        have h' : kdE ε false i = kdE ε true j := h
        rw [h', h2] at h1; exact absurd h1 (by decide)
      · exact congrArg Sum.inr ((kdE ε false).injective h)
    · intro a
      cases h : ε a
      · obtain ⟨i, hi⟩ := kdE_surj' ε false a h
        exact ⟨Sum.inr i, hi⟩
      · obtain ⟨i, hi⟩ := kdE_surj' ε true a h
        exact ⟨Sum.inl i, hi⟩)
lemma kdPr_inj (ε : Fin n → Bool) (s : Bool) : Function.Injective (kdPr ε s) := by
  intro x y h
  have h1 : kdE ε s x.1.1 = kdE ε s y.1.1 := congrArg (fun z : KPair ε => z.1.1) h
  have h2 : kdE ε s x.1.2 = kdE ε s y.1.2 := congrArg (fun z : KPair ε => z.1.2) h
  exact Subtype.ext (Prod.ext ((kdE ε s).injective h1) ((kdE ε s).injective h2))
lemma kdPr_surj (ε : Fin n → Bool) (x : KPair ε) : ∃ ij, kdPr ε (ε x.1.1) ij = x := by
  obtain ⟨⟨a, b⟩, hba, hab⟩ := x
  obtain ⟨i, hi⟩ := kdE_surj ε a
  obtain ⟨j, hj⟩ := kdE_surj' ε (ε a) b hab.symm
  have hba' : b < a := hba
  refine ⟨⟨(i, j), (kdE ε (ε a)).lt_iff_lt.1 (by rw [hi, hj]; exact hba')⟩, ?_⟩
  apply Subtype.ext
  show (kdE ε (ε a) i, kdE ε (ε a) j) = (a, b)
  rw [hi, hj]
def kdPx (ε : Fin n → Bool) :
    {ab : Fin (pOf ε) × Fin (pOf ε) // ab.2 < ab.1} ⊕ {ab : Fin (qOf ε) × Fin (qOf ε) // ab.2 < ab.1} ≃
      KPair ε :=
  Equiv.ofBijective (Sum.elim (kdPr ε true) (kdPr ε false)) (by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (kdPr_inj ε true h)
      · have h1 := ε_kdE ε true i.1.1
        have h2 := ε_kdE ε false j.1.1
        have h' : kdE ε true i.1.1 = kdE ε false j.1.1 := congrArg (fun z : KPair ε => z.1.1) h
        rw [h', h2] at h1; exact absurd h1 (by decide)
      · have h1 := ε_kdE ε false i.1.1
        have h2 := ε_kdE ε true j.1.1
        have h' : kdE ε false i.1.1 = kdE ε true j.1.1 := congrArg (fun z : KPair ε => z.1.1) h
        rw [h', h2] at h1; exact absurd h1 (by decide)
      · exact congrArg Sum.inr (kdPr_inj ε false h)
    · intro x
      obtain ⟨ij, hij⟩ := kdPr_surj ε x
      revert ij
      cases ε x.1.1
      · intro ij hij; exact ⟨Sum.inr ij, hij⟩
      · intro ij hij; exact ⟨Sum.inl ij, hij⟩)
def kdRe (α β γ δ : Type*) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] : ((α × β) × (γ × δ)) ≃ᵐ ((α × γ) × (β × δ)) :=
  (MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
    ((MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl δ))).trans
        MeasurableEquiv.prodAssoc))).trans MeasurableEquiv.prodAssoc.symm
def realCoordinatesSplitBySign (ε : Fin n → Bool) : (Fin n → ℝ) ≃ᵐ (Fin (pOf ε) → ℝ) × (Fin (qOf ε) → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (kdIx ε)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (pOf ε) ⊕ Fin (qOf ε) => ℝ))
def complexCoordinatesSplitBySign (ε : Fin n → Bool) : (KPair ε → ℂ) ≃ᵐ
    ({ab : Fin (pOf ε) × Fin (pOf ε) // ab.2 < ab.1} → ℂ) × ({ab : Fin (qOf ε) × Fin (qOf ε) // ab.2 < ab.1} → ℂ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : KPair ε => ℂ) (kdPx ε)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ))
def kdT (ε : Fin n → Bool) : KCo ε ≃ᵐ UCo (pOf ε) × UCo (qOf ε) :=
  ((realCoordinatesSplitBySign ε).prodCongr (complexCoordinatesSplitBySign ε)).trans (kdRe _ _ _ _)
section KDChart
open Set Topology
variable {N : ℕ}
def kdF (N : ℕ) (x : UCo N) : Fin N → Fin N → ℂ := Matrix.of.symm (NormedSpace.exp (skMat x))
section KDCont
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end KDCont
end KDChart
end ReciprocityTheory.ChartRestriction.DS


