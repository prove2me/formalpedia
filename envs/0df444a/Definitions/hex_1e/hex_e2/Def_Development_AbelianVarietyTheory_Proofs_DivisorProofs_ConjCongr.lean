-- Prove2me | Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:43.116075+00:00
-- url     : https://prove2.me/theorems/1ee2e750-390d-5b2b-8cbf-32ff80ad83d4
-- title:
--   Conj Congr
-- statement:
--   Definitions and structural lemmas for Conj Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjCongr.lean

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal
open scoped Formalism.Per
namespace GlobalTheory.ConjPeriod
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
def uj (T : LocTied l P AI) (j : ℕ) : Per.Acris l →+* P.R.BdR :=
  (P.ιB : P.R.B →+* P.R.BdR).comp
    (T.eB.symm.toRingHom.comp ((algebraMap (Per.Acris l) (Per.Bcris l)).comp (GlobalTheory.MemLoc.phiA l ^ j)))
def Compat (T : LocTied l P AI) (K : FinExt l) (j : ℕ) (s : ↥K.1 →ₐ[ℚ_[l]] Om l) : Prop :=
  ∀ w : W0 K, uj T j (aC l (wA l (fK K) w)) =
    algebraMap (Om l) P.R.BdR (s (oK K (thetaW (fK K) K w)))
def conj (T : LocTied l P AI) (K : FinExt l) (j : ℕ) (s : ↥K.1 →ₐ[ℚ_[l]] Om l) (h : Compat T K j s) :
    BK K →+* P.R.BdR :=
  liftB (uj T j) ((algebraMap (Om l) P.R.BdR).comp (s : ↥K.1 →+* Om l)) h
end GlobalTheory.ConjPeriod
end


