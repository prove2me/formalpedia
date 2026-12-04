-- Prove2me | Definitions.hex_46.hex_7f.Def_Development_AutomorphicArithmetic_AdelicQuotients_RestrictedProductFiniteAdelicGL
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_RestrictedProductFiniteAdelicGL
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:49:38.382169+00:00
-- url     : https://prove2.me/theorems/467f0180-e5e9-5d5b-8db3-8d68d2c1d378
-- title:
--   Restricted Product Finite Adelic GL
-- statement:
--   Definitions and structural lemmas for Restricted Product Finite Adelic GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/RestrictedProductFiniteAdelicGL.lean

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open scoped NumberField.AdeleRing RestrictedProduct
namespace UpperTheory.OpenSubgroupProjection
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
abbrev RF : Type :=
  Πʳ v : Pl K, [GL (Fin n) (v.adicCompletion K), KF K n v]
noncomputable def phi : GA K n ≃ₜ GL (Fin n) (InfiniteAdeleRing K) × RF K n :=
  (AdelicGLn.prodEquiv K n).toHomeomorph.trans
    (Homeomorph.prodCongr (Homeomorph.refl _) (AdelicGLn.finiteRestrictedEquiv K n).toHomeomorph)
end UpperTheory.OpenSubgroupProjection


