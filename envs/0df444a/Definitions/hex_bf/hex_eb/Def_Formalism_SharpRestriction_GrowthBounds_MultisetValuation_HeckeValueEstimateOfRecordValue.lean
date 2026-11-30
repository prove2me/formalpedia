-- Prove2me | Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:11.315056+00:00
-- url     : https://prove2.me/theorems/bfeb3fd2-3fcf-55d5-a663-cae78cacb99e
-- title:
--   Hecke Value Estimate Of Record Value
-- statement:
--   Definitions and structural lemmas for Hecke Value Estimate Of Record Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
section Num
variable {n' k1 : ℕ}
end Num
section Main
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def RestTmFQ : Prop := ∀ (v : X.Pl) (i j : ℕ), ∀ F ∈ X.FQ j, X.Tm v i j F ∈ X.FQ j
def TmR (hT : RestTmFQ X) (v : X.Pl) (j i : ℕ) : Module.End X.G.Kf (X.FQ j) :=
  (TmLin X v i j).restrict fun F hF => hT v i j F hF
def KkR (h3b : ∀ j < X.mm, ∀ F ∈ X.FQ j, X.Kz j F ∈ X.FQ (j + 1)) (j : ℕ) :
    X.FQ j →ₗ[X.G.Kf] X.FQ (j + 1) :=
  if h : j < X.mm then (X.Kz j).restrict fun F hF => h3b j h F hF else 0
end Main
section Main2
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def uExt (u : ℕ → X.G.Kf) : ℕ → X.G.Kf := fun a => if a ∈ Icc 1 X.mm then u a else 1
end Main2
section Assemble
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def RestHecke : Prop :=
  ∀ v, ∃ u m : ℕ → X.G.Kf, (∀ l ∈ Icc 1 X.mm, X.vEqK (u l) 0) ∧ (∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) ∧
    ∀ j < X.mm, ∀ i : ℕ, ∀ F ∈ X.FQ j, X.ecal v i (j + 1) (X.Kz j F) =
      (u (j + 1) ^ i) • X.Kz j (∑ l ∈ range (i + 1),
        (MvPolynomial.eval (fun x : Fin (X.t + 1) => m (j + 1) * X.qh v x.val)
          (MvPolynomial.esymm (Fin (X.t + 1)) X.G.Kf l)) • X.ecal v (i - l) j F)
end Assemble
end Formalism.MainNotions.FormalGroupSystem.Pf


