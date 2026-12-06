-- Prove2me | solution 1 for GlobalTheory.CurveRootGeometry.FrobFin.isFinite_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:00.717637+00:00
-- url     : https://prove2.me/submissions/5ab2c4f5-f0d0-4064-9400-3fef2b535964

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_8d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPoints
import Theorems.hex_6d.hex_6b.Thm_GlobalTheory_CurveRootGeometry_FrobFin_isIntegralHom_frob
import Theorems.hex_34.hex_18.Thm_GlobalTheory_CurveRootGeometry_FrobFin_isIso_frob_spec
import Theorems.hex_34.hex_16.Thm_GlobalTheory_VB_natCast_eq_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.FrobFin
namespace GlobalTheory.CurveRootGeometry.FrobFin
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [PerfectField k] [CharP k q]
    (C : Scheme.{0}) [Algebra k Γ(C, ⊤)], LocallyOfFiniteType (strHom k C) →
    IsFinite (frob C q (natCast_eq_zero C q k)) ∧
      ∀ x : C, frob C q (natCast_eq_zero C q k) x = x := by
  intro q _ k _ _ _ C _ hC
  refine ⟨?_, fun x => rfl⟩
  have hk : (q : Γ(Spec (.of k), ⊤)) = 0 :=
    SS.FrobField.cast_zero_sp k (CharP.cast_eq_zero k q)
  have := isIso_frob_spec q k hk
  have e := frob_naturality q hk (strHom k C) (natCast_eq_zero C q k)
  have : LocallyOfFiniteType (frob C q (natCast_eq_zero C q k) ≫ strHom k C) := by
    rw [e]; infer_instance
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).2
    ⟨isIntegralHom_frob q C _, locallyOfFiniteType_of_comp _ (strHom k C)⟩
end GlobalTheory.CurveRootGeometry.FrobFin
