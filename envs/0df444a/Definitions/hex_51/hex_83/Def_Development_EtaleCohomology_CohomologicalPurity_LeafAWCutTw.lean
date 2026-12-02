-- Prove2me | Definitions.hex_51.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutTw
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafAWCutTw
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:37.601944+00:00
-- url     : https://prove2.me/theorems/518370f7-0928-5e97-840e-e82e3bb73968
-- title:
--   Leaf AWCut Tw
-- statement:
--   Definitions and structural lemmas for Leaf AWCut Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAWCutTw.lean

import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Definitions.hex_b9.hex_c7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafLocalizationPropertiesOfComponents
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Definitions.hex_9c.hex_8e.Def_Development_EtaleCohomology_TateTwists_TwFGenInjPf
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleFoundations
namespace LateralTheory.CohomologicalPurity.LeafAWCutTw
theorem ulift_smul_eq_nsmul {q : ℕ} [NeZero q] {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M]
    (r : ULift.{1} (ZMod q)) (m : M) : r • m = r.down.val • m := by
  have : r = ((r.down.val : ℕ) : ULift.{1} (ZMod q)) := by
    cases r with
    | up a =>
      change ULift.up a = ULift.up ((a.val : ℕ) : ZMod q)
      rw [ZMod.natCast_zmod_val]
  conv_lhs => rw [this]
  exact Nat.cast_smul_eq_nsmul _ _ _
section Lift
variable {q : ℕ} [NeZero q] (i : ℤ) (M : Shv (ZMod q)) (e : ∀ U : Scheme.{0}, Prim q Γ(U, ⊤) → Sec M U)
  (hn : ∀ (V U : Scheme.{0}) (g : V ⟶ U) ζ, Sec.res g (e U ζ) = e V (ζ.map g.appTop.hom))
  (hr : ∀ (U : Scheme.{0}) (ζ ξ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ), ξ.1 = ζ.1 ^ (a : ZMod q).val →
    e U ξ = ((a ^ i : (ZMod q)ˣ) : ZMod q).val • e U ζ)
def liftL (U : Scheme.{0}) : ((Prim q Γ(U, ⊤) →₀ ULift.{1} (ZMod q)) ⧸ twRel q i Γ(U, ⊤)) →ₗ[ULift.{1} (ZMod q)] Sec M U :=
  Submodule.liftQ _ (Finsupp.linearCombination _ (e U)) (by
    refine Submodule.span_le.2 ?_
    rintro x ⟨ζ, ξ, a, h, rfl⟩
    change Finsupp.linearCombination _ (e U) _ = 0
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, hr U ζ ξ a h,
      ulift_smul_eq_nsmul, sub_self])
def liftP : Scheme.Γ ⋙ twF q i ⟶ M.obj where
  app U := ModuleCat.ofHom (liftL i M e hr U.unop)
  naturality U V g := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun ζ b => ?_))
    revert ζ
    intro (ζ : Prim q Γ(U.unop, ⊤))
    change Finsupp.linearCombination _ (e V.unop) (Finsupp.mapDomain (Prim.map g.unop.appTop.hom) (Finsupp.single ζ b)) =
      Sec.res g.unop (Finsupp.linearCombination _ (e U.unop) (Finsupp.single ζ b))
    rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single, ← hn]
    exact (map_smul _ _ _).symm
end Lift
end LateralTheory.CohomologicalPurity.LeafAWCutTw


