-- Prove2me | Definitions.hex_a8.hex_60.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_FreeEtaleSheafLiftExists
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_FreeEtaleSheafLiftExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:35.964433+00:00
-- url     : https://prove2.me/theorems/a8606ccf-84d5-5ba1-9a51-44ce2ffe7a3f
-- title:
--   Free Etale Sheaf Lift Exists
-- statement:
--   Definitions and structural lemmas for Free Etale Sheaf Lift Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/FreeEtaleSheafLiftExists.lean

import Mathlib
import Definitions.hex_27.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_LeafShMapZeroOf
import Theorems.hex_5b.hex_5d.Thm_LateralTheory_E_LeafShMapZeroPf_Cov_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
namespace UpperTheory.Cb.HomologyEvaluation
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
end UpperTheory.Cb.HomologyEvaluation
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace UpperTheory.Cb.HomologyEvaluation
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafShMapZeroPf LateralTheory.E.LeafShMapZeroPf.Gen
variable {B : Scheme.{0}} {q : ℕ}
def ev (H : SShv B q) (U : B.Etale) :
    ((F0 B q).obj U ⟶ H) ≃ ToType (H.obj.obj (op U)) :=
  ((sheafificationAdjunction (EtTop B) (ModuleCat.{1} (ULift.{1} (ZMod q)))).homEquiv _ H).trans
    ((((ModuleCat.adj (ULift.{1} (ZMod q))).whiskerRight B.Etaleᵒᵖ).homEquiv
      (uliftYoneda.{1}.obj U) H.obj).trans uliftYonedaEquiv)
end UpperTheory.Cb.HomologyEvaluation


