-- Prove2me | Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T21:29:22.387447+00:00
-- url     : https://prove2.me/theorems/7f855d85-2a4b-4247-bb49-6a8e8ae09936
-- title:
--   Reduction Lemmas
-- statement:
--   Definitions and structural lemmas for Reduction Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ReductionLemmas.lean

import Mathlib
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
namespace CrystallineSemistableComparison.CyclicComplexMaps
open GlobalTheory.EtC
variable {Q : ℕ} [NeZero Q]
theorem zmod_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module (ULift.{1} (ZMod Q)) M]
    [Module (ULift.{1} (ZMod Q)) N] (f : M →+ N) (c : ULift.{1} (ZMod Q)) (x : M) : f (c • x) = c • f x := by
  have hc : c = ((c.down.val : ℕ) : ULift.{1} (ZMod Q)) :=
    ULift.ext _ _ (ZMod.natCast_zmod_val c.down).symm
  rw [hc]
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul]
def shHom {F G : Shv (ZMod Q)} (a : ∀ U : Scheme.{0}, Sec F U →+ Sec G U)
    (ha : ∀ {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U), Sec.res g (a U x) = a V (Sec.res g x)) : F ⟶ G :=
  ⟨{ app := fun U => ModuleCat.ofHom { toFun := a U.unop, map_add' := map_add _, map_smul' := zmod_smul (a U.unop) }
     naturality := fun U V g => by
       ext x
       exact (ha g.unop x).symm }⟩
def cxHom {I J : Cx (ZMod Q)} (σ : SemiMap I J) : I ⟶ J where
  f s := shHom (fun U => σ.app U s) (fun g x => σ.nat g s x)
  comm' s t _ := by
    apply Sheaf.hom_ext
    ext U x
    exact σ.comm U.unop s t x
end CrystallineSemistableComparison.CyclicComplexMaps


