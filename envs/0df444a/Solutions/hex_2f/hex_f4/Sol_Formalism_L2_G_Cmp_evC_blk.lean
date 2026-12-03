-- Prove2me | solution 1 for Formalism.L2.G.Cmp.evC_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:22.887535+00:00
-- url     : https://prove2.me/submissions/0e389481-f365-4776-bb8c-5fabcaf1a57c

import Definitions.hex_2a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValRat
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Theorems.hex_2c.hex_c9.Thm_Formalism_L2_G_Cmp_blk_hAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_92.hex_9c.Thm_Formalism_L2_G_Cmp_evC_natAct
import Theorems.hex_b3.hex_ae.Thm_Formalism_L2_G_Cmp_map_natActR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ} {G : GAtP p}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (A : LocAt F E n G) (tE : Tau → E →+* LL) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
    (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ) (htE : ∀ τ x, embLL (tE τ x) = emb τ x)
    (γ : GL (Fin n) E) (hU : cT (σ : E →+* E) (A.B⁻¹ * γ * A.B).1 * (A.B⁻¹ * γ * A.B).1 = 1)
    (Gm : Tau → Matrix (Fin n) (Fin n) ℂ)
    (z z' : Frames Gm) (hz : IsTr (atInf emb γ) z z') (Q : XR G.P LL) :
    evC G.P A.rk pos Gm (crdB emb A.B) (MvPolynomial.map embLL (natActR G.P LL (blkLL A σ tE pos γ) Q)) z' =
      evC G.P A.rk pos Gm (crdB emb A.B) (MvPolynomial.map embLL Q) z := by
  rw [map_natActR]
  have h1 : (fun v s => Matrix.GeneralLinearGroup.map embLL (blkLL A σ tE pos γ v s)) =
      hAt G.P A.rk pos (atInfGL emb A.B⁻¹) (atInfGL emb γ) := by
    funext v s
    exact blk_hAt A tE pos emb embLL htE γ hU v s
  rw [h1]
  exact evC_natAct G.P A.rk pos Gm (atInfGL emb A.B⁻¹) (atInfGL emb γ) z z' hz (MvPolynomial.map embLL Q)
end Formalism.L2.G.Cmp
