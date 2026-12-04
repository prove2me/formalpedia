-- Prove2me | Definitions.hex_3c.hex_c8.Def_Development_AutomorphicArithmetic_AdelicQuotients_RestrictedProductExtensionOfBaseRegroup
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_RestrictedProductExtensionOfBaseRegroup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:48:52.252773+00:00
-- url     : https://prove2.me/theorems/3cc807ec-21cb-5104-af05-fbf56a4ceaa8
-- title:
--   Restricted Product Extension Of Base Regroup
-- statement:
--   Definitions and structural lemmas for Restricted Product Extension Of Base Regroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/RestrictedProductExtensionOfBaseRegroup.lean

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
import Definitions.hex_c1.hex_09.Def_GroundTheory_AutomorphicForms_RestrictedProductMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open Filter
namespace UpperTheory.ConvolutionTheory.T4.RPGroup
section
universe u
variable {W V : Type} {I : V → Type}
variable {G Gi : Type} {H : W → Type} {Gv : V → Type} [Group G] [Group Gi] [∀ w, Group (H w)]
  [∀ v, Group (Gv v)] [TopologicalSpace G] [TopologicalSpace Gi] [∀ w, TopologicalSpace (H w)]
  [∀ v, TopologicalSpace (Gv v)] [T2Space Gi] [∀ v, T2Space (Gv v)]
end
end UpperTheory.ConvolutionTheory.T4.RPGroup


