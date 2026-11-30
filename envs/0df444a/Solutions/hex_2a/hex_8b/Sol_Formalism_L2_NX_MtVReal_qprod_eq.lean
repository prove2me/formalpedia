-- Prove2me | solution 1 for Formalism.L2.NX.MtVReal.qprod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:27.503439+00:00
-- url     : https://prove2.me/submissions/596be21c-c2df-49d2-b0a9-e403f1d99ab1

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Theorems.hex_14.hex_9c.Thm_Formalism_L2_NX_gVal_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open NX
attribute [instance] NExpTied.acgWt NExpTied.modWt NExpTied.fdWt
open Formalism.L2.NX
namespace Formalism.L2.NX
namespace MtVReal
theorem _root_.solution {D : D7} {i : D.ntw.Tw} {j : ℕ} {b : Bool} {k : ℕ} {Q : Finset (PlE D.host)}
    {ψ ψ' : G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ} {e : ℤ} {W₀ : Type} [AddCommGroup W₀]
    [Module (FractionRing (D.ntw.O i)) W₀] {ρ₀ : Representation (FractionRing (D.ntw.O i)) (GQ D.host.E D.R.nV) W₀}
    {τ : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk), (ZMod (D.host.g kv.1))ˣ →* (FractionRing (D.ntw.O i))ˣ}
    (M : MtVReal D i j b k Q ψ e W₀ ρ₀ τ) (M' : MtVReal D i j b k Q ψ' e W₀ ρ₀ τ)
    (hJ : M.J = M'.J) (hχ : ∀ κ (h : κ ∈ M.J) (h' : κ ∈ M'.J), M.χ ⟨κ, h⟩ = M'.χ ⟨κ, h'⟩)
    (hQP : M'.QP = M.QP) (hDP : M'.DP = M.DP) (hsp : M'.sp = M.sp)
    (hg : ∀ κ, (∏ kv : (Σ kk : Fin 2, D.nd.PlG kk),
        gVal D i k b kv (M.sp (pG D kv)) (M.redG kv) (τ kv) (locM (M.sp (pG D kv)) κ)) =
      ∏ kv : (Σ kk : Fin 2, D.nd.PlG kk),
        gVal D i k b kv (M'.sp (pG D kv)) (M'.redG kv) (τ kv) (locM (M'.sp (pG D kv)) κ))
    (κ : GAf D.host.E D.R.nV) (h : κ ∈ M.J) :
    (∏ P ∈ M.QP, ofOk D i k (tameVal ψ P e (resRep (M.sp P) P (detT D.R.r (locM (M.sp P) κ)))).1) =
      ∏ P ∈ M.QP, ofOk D i k (tameVal ψ' P e (resRep (M.sp P) P (detT D.R.r (locM (M.sp P) κ)))).1 := by
  have h' : κ ∈ M'.J := hJ ▸ h
  have e1 := M.chi_eq κ h
  have e2 := M'.chi_eq κ h'
  rw [hχ κ h h', e2, hQP, hDP, ← hg κ, hsp] at e1
  have hA : (∏ kv : (Σ kk : Fin 2, D.nd.PlG kk),
      gVal D i k b kv (M.sp (pG D kv)) (M.redG kv) (τ kv) (locM (M.sp (pG D kv)) κ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun kv _ => (gVal_isUnit D i k b kv _ _ _ _).ne_zero
  have hC : (∏ P ∈ M.DP, ofO0 D i k (tameVal (D.ntw.delta i) P (if b then e else -e)
      (resRep (M.sp P) P (detT D.R.r (locM (M.sp P) κ)))).1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P _ => ((Units.isUnit _).map (ofO0 D i k)).ne_zero
  exact (mul_left_cancel₀ hA (mul_right_cancel₀ hC e1)).symm
end MtVReal
end Formalism.L2.NX
