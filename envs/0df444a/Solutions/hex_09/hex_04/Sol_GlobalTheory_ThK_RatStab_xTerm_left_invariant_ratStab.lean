-- Prove2me | solution 1 for GlobalTheory.ThK.RatStab.xTerm_left_invariant_ratStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T23:08:26.274148+00:00
-- url     : https://prove2.me/submissions/8e1373d4-d561-4592-97bf-67344fd33148

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleFirstStatement
import Definitions.hex_2a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerLocalFactor
import Theorems.hex_51.hex_af.Thm_GlobalTheory_T_doubling_eigen_intertwiner_triple_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RatStab
namespace GlobalTheory.ThK.RatStab
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Φ ∈ PolData B G.M, ∀ h, ∀ q ∈ ratU σ G.V.J ⊓ Subgroup.closure {g : UA σ G.V.J | mat g *ᵥ incV F H.x = incV F H.x}, ∀ g,
      thetaSum F (e (G.M.co.rho B.ψ (shiftA H H' 1) (om (q * g, h) Φ))) = thetaSum F (e (G.M.co.rho B.ψ (shiftA H H' 1) (om (g, h) Φ))) :=
  GlobalTheory.T.doubling_eigen_intertwiner_triple_first
end GlobalTheory.ThK.RatStab
