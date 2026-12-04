-- Prove2me | solution 1 for GlobalTheory.CompHt.sum_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:44:44.374212+00:00
-- url     : https://prove2.me/submissions/c3c9d784-aba5-43cf-87aa-cea92b7c5a15

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_7f.hex_09.Thm_GlobalTheory_CompHt_aeval_coordSubst
import Theorems.hex_8b.hex_c2.Thm_GlobalTheory_CompHt_coordSubst_coordSubst
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K : Type} [Field K] {N N' : ℕ}
namespace GlobalTheory.CompHt
theorem _root_.solution {Ω : Type} [CommRing Ω] [Algebra K Ω] {M : Matrix (Fin N) (Fin N') K}
    {P : Matrix (Fin N') (Fin N) K} (h : M * P = 1) (y : Fin N → Ω) (j : Fin N) :
    ∑ k, algebraMap K Ω (P k j) * ∑ i, algebraMap K Ω (M i k) * y i = y j := by
  have := aeval_coordSubst M y (coordSubst P (X j))
  rw [coordSubst_coordSubst h, aeval_X, aeval_coordSubst, aeval_X] at this
  exact this.symm
end GlobalTheory.CompHt
