-- Prove2me | Definitions.hex_b5.hex_ed.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_HkOfPush
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_HkOfPush
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:40:13.630626+00:00
-- url     : https://prove2.me/theorems/b5eda504-2bef-5a07-b004-b9467d715b94
-- title:
--   Hk Of Push
-- statement:
--   Definitions and structural lemmas for Hk Of Push, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/HkOfPush.lean

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def corrM (M : Model l K) (T : Corr l M.X) : Model l K := ⟨T.Z, T.p ≫ M.p⟩
def corrP (M : Model l K) (T : Corr l M.X) : E.gb (corrM M T) ⟶ E.gb M :=
  GlobalTheory.Et.geomMap (PadicAlgCl l) (corrM M T).q (Model.genMap (M := corrM M T) (N := M) T.p rfl) (Model.genMap_q (M := corrM M T) (N := M) T.p rfl)
def HkOfPush : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (M : Model l K) (T : Corr l M.X)
  (hr : T.r ≫ M.p = T.p ≫ M.p) (j : ℕ) (t : (corrM M T).V j →ₗ[ℚ_[l]] M.V j), LateralTheory.EtaleTrace.IsPush l (corrP M T) j t →
  IsHk M T hr j (t ∘ₗ Model.pullV (M := corrM M T) (N := M) T.r hr j)
end UpperTheory.Ru.crystallineComparison


