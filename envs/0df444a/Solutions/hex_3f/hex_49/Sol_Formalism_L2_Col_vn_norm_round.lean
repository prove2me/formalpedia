-- Prove2me | solution 1 for Formalism.L2.Col.vn_norm_round
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:38:18.159826+00:00
-- url     : https://prove2.me/submissions/36d24038-c40d-4e88-bfdf-f4e76eaf0394

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Theorems.hex_dd.hex_6e.Thm_Formalism_L2_Col_vn_inv_natCast_mul_re
import Theorems.hex_f7.hex_2b.Thm_Formalism_L2_Col_vn_pairAt_re
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_15.hex_e8.Thm_Formalism_L2_Col_GSD_Rat_maj_eq
import Theorems.hex_6b.hex_c8.Thm_Formalism_L2_Col_frame_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (lam : X.Tau → DomWeight n) (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
set_option maxHeartbeats 1000000
namespace Formalism.L2.Col
theorem _root_.solution (h : (formGSD (roundPk X lam L) Λ).Ok) (R : (formGSD (roundPk X lam L) Λ).Rat) (s : X.K →+* ℂ)
    (o : Frames (gramC (1 : Matrix (Fin n) (Fin n) X.E) (embAt s X.emb))) (ho : o.IsON)
    (φ : (formGSD (roundPk X lam L) Λ).EqFun) :
    (majAt ((formGSD (roundPk X lam L) Λ).hB h) (stdFrame ((formGSD (roundPk X lam L) Λ).hGram h)) (InfinitePlace.mk s) φ φ).re =
      (letI := h.fintypeCl
       ∑ c : (formGSD (roundPk X lam L) Λ).Cl,
        (((Nat.card (MulAction.stabilizer (formGSD (roundPk X lam L) Λ).G ((formGSD (roundPk X lam L) Λ).outSec.rep c)) : ℕ) : ℂ)⁻¹).re *
          (∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf lam τ)) *
          (nfAll lam
            (subP o.1 (MvPolynomial.map s
              (φ.1 ((formGSD (roundPk X lam L) Λ).outSec.rep c) : VV X.K lam).1))
            (subP o.1 (MvPolynomial.map s
              (φ.1 ((formGSD (roundPk X lam L) Λ).outSec.rep c) : VV X.K lam).1))).re) := by
  let _ := h.fintypeCl
  rw [R.maj_eq h]
  unfold GSD.ipAt
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hw : ((((formGSD (roundPk X lam L) Λ).toCSD h).wt c : ℕ) : ℂ) =
      ((Nat.card (MulAction.stabilizer (formGSD (roundPk X lam L) Λ).G ((formGSD (roundPk X lam L) Λ).outSec.rep c)) : ℕ) : ℂ) := by
    congr 1
    exact (@Nat.card_eq_fintype_card _ (h.fintypeStab ((formGSD (roundPk X lam L) Λ).outSec.rep c))).symm
  rw [hw, vn_inv_natCast_mul_re, mul_assoc]
  congr 1
  exact vn_pairAt_re lam L Λ s o (frame_std _ o ho) _
end Formalism.L2.Col
