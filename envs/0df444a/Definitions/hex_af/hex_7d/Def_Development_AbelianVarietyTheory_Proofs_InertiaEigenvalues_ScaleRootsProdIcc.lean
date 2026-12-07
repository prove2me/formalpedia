-- Prove2me | Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:01:32.740128+00:00
-- url     : https://prove2.me/theorems/af7d32fe-27ca-5de4-9760-616917d03a22
-- title:
--   Scale Roots Prod Icc
-- statement:
--   Definitions and structural lemmas for Scale Roots Prod Icc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
noncomputable section
namespace GlobalTheory.UseLoc.InstPoly
open Polynomial
section Alg
end Alg
section Val
variable {l : ℕ} [Fact l.Prime]
end Val
end GlobalTheory.UseLoc.InstPoly
namespace GlobalTheory.UseLoc.InstPoly
open Polynomial
section Main
variable {D : D7} {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}
abbrev phiC (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) : D.nd.O i →+* ↥(OL C.LL) :=
  (incO C.le).comp (D.nbr i w hw).eO.toRingHom
end Main
end GlobalTheory.UseLoc.InstPoly


