-- Prove2me | Definitions.hex_a3.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfDetProduct
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfDetProduct
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:36:20.151789+00:00
-- url     : https://prove2.me/theorems/a3d2c5db-cb04-5d3e-b289-d0027331c59b
-- title:
--   Gram Flag Family Of Det Product
-- statement:
--   Definitions and structural lemmas for Gram Flag Family Of Det Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramFlagFamilyOfDetProduct.lean

import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def DetProductFormula : Prop :=
  ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl Cg cb Cu cT CT C0 A : ℝ),
  Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A →
  ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u →
  ∀ Λ : LatV D, IsRowLat D F0 Λ →
  ∀ F' : FlagU D u', IsTermF D Λ (lf D F0) F' → IsGeneric Λ (gS D) (lf D F0) F' →
    NG Λ (lf D F0) F' = ∏ τ, Cnt.Gz D (Tu D u) (Tu D u') (ZhatL (lf D F0) F') τ
end Formalism.MainNotions.GramProductBounds
end


