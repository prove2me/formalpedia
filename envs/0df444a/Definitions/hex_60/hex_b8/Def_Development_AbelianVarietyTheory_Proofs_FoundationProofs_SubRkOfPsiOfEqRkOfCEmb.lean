-- Prove2me | Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:13:08.386632+00:00
-- url     : https://prove2.me/theorems/60b8e2c5-1a37-4499-ae06-d8f4ce7716a2
-- title:
--   Sub Rk Of Psi Of Eq Rk Of CEmb
-- statement:
--   Definitions and structural lemmas for Sub Rk Of Psi Of Eq Rk Of CEmb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubRkOfPsiOfEqRkOfCEmb.lean

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Theorems.hex_28.hex_da.Thm_Formalism_L2_Geo_cm_type_meets_conjugate_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField
namespace GlobalTheory
def trivialIntersectionTheory (d : ℕ) : DV.ITh where
  LB := Unit
  Ch := ℚ
  c1 := fun _ => 0
  VDiv := ℚ
  cD := 0
  capDeg := 0
  divP := 1
  cD_divP := rfl
  dim := d
def trivialFlagPair (d r : ℕ) : DV.FPair (trivialIntersectionTheory d) r where
  x := fun _ => ()
  x' := fun _ => ()
  Dv := fun _ => 0
  hx := fun _ => by
    rw [map_zero, sub_zero]
theorem sub_rkOf_psiOf_eq_rkOf_cEmb (D : D7) (p : ℕ) [Fact p.Prime] (jc : DV.KW p →+* ℂ)
    (N j : ℕ) (hj : j ≤ N) (τ : DV.Emb D p) :
    N - DV.rkOf (DV.PsiOf D jc) N j τ = DV.rkOf (DV.PsiOf D jc) N j (DV.cEmb D τ) := by
  have h := Formalism.L2.Geo.cm_type_meets_conjugate_pair p jc τ
  unfold DV.rkOf
  by_cases hτ : τ ∈ DV.PsiOf D jc
  · rw [if_pos hτ, if_neg (h.1 hτ)]
  · have hc : DV.cEmb D τ ∈ DV.PsiOf D jc := by
      by_contra hn
      exact hτ (h.2 hn)
    rw [if_neg hτ, if_pos hc]
    omega
def trivialAdmissibleModel (D : D7) (p : ℕ) [Fact p.Prime] (jc : DV.KW p →+* ℂ)
    (N j : ℕ) (hj : j ≤ N) : DV.Mdl D p N (DV.rkOf (DV.PsiOf D jc) N j) where
  Z := trivialIntersectionTheory (Formalism.DegreeFormula.dimFl D.what₂.Tau N + 1)
  cov := 1
  cov_pos := Nat.one_pos
  lvl := 0
  lie := fun _ => trivialFlagPair _ _
  om := fun _ => trivialFlagPair _ _
  lieW := trivialFlagPair _ _
  omW := trivialFlagPair _ _
  om_dual := fun τ =>
    ⟨finCongr (sub_rkOf_psiOf_eq_rkOf_cEmb D p jc N j hj τ), fun _ => neg_zero.symm⟩
  dim_eq := rfl
  omW_dual := ⟨Equiv.refl _, fun _ => neg_zero.symm⟩
end GlobalTheory
end


