-- Prove2me | solution 1 for GlobalTheory.CurveRootGeometry.FrobFin.isIso_frob_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:51:00.881487+00:00
-- url     : https://prove2.me/submissions/afa52a04-7c68-4434-adc0-5ed993fe6b4d

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_8d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPoints
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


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
theorem _root_.solution (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [PerfectField k] [CharP k q]
    (h : (q : Γ(Spec (.of k), ⊤)) = 0) : IsIso (frob (Spec (.of k)) q h) := by
  have e : frob (Spec (.of k)) q h = Spec.map (CommRingCat.ofHom (frobenius k q)) :=
    SS.FrobField.absFrob_spec k q 1 Fact.out h (frobenius k q)
      (fun c => by rw [pow_one, frobenius_def])
  rw [e]
  have : IsIso (CommRingCat.ofHom (frobenius k q)) :=
    (frobeniusEquiv k q).toCommRingCatIso.isIso_hom
  infer_instance
end GlobalTheory.CurveRootGeometry.FrobFin
