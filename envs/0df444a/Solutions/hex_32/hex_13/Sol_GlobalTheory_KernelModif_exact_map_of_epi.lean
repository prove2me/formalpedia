-- Prove2me | solution 1 for GlobalTheory.KernelModif.exact_map_of_epi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:33:46.241751+00:00
-- url     : https://prove2.me/submissions/463bc2c2-cdd1-49f9-bfac-6c8a5d275f1c

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfInjectiveCodimOne
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelKernelVectorBundle
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KernelModif
namespace GlobalTheory.KernelModif
theorem _root_.solution {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] (Φ : C ⥤ D)
    [Φ.PreservesZeroMorphisms] (S : ShortComplex C) [PreservesColimit (parallelPair S.f 0) Φ] (hS : S.Exact)
    [Epi S.g] : (S.map Φ).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.mapIsColimit _ hS.gIsCokernel Φ)
end GlobalTheory.KernelModif
