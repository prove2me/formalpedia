-- Prove2me | solution 1 for GlobalTheory.PerfdLat.frobenius_quot_T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:35:37.000774+00:00
-- url     : https://prove2.me/submissions/1d10b748-3f28-4368-8234-5249042a141a

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
import Theorems.hex_32.hex_61.Thm_GlobalTheory_PerfdLat_FrobQuot_psi_cls
import Theorems.hex_77.hex_d9.Thm_GlobalTheory_PerfdLat_FrobQuot_psi_smul
import Theorems.hex_51.hex_49.Thm_GlobalTheory_PerfdLat_FrobQuot_psi_injective
import Theorems.hex_ee.hex_ed.Thm_GlobalTheory_PerfdLat_FrobQuot_psi_surjective
import Theorems.hex_a1.hex_35.Thm_GlobalTheory_PerfdLat_FrobQuot_bil_mk
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_add
import Theorems.hex_3a.hex_e9.Thm_GlobalTheory_PerfdLat_CycElem_theta_phiInv_pow
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat
open FrobQuot
namespace GlobalTheory.PerfdLat
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R)
    (c : ConstTate (eps S) G), ∀ r, ∃ ψ : QQ D c (r + 1) →+ QQ D c r,
      (∀ (k : Fin G.height → Ainf p S.R) (x : H D c (r + 1)) (y : H D c r), k ∈ K D c (r + 2) →
        (zeta S.ε 1 - 1) • piMap (fontaineTheta S.R p) _ k = (zeta S.ε (r + 2) - 1) • (x : Fin G.height → S.R) →
        (zeta S.ε 1 - 1) • piMap (fontaineTheta S.R p) _ (piMap WittVector.frobenius _ k) =
          (zeta S.ε (r + 1) - 1) • (y : Fin G.height → S.R) →
        ψ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
      ∀ f : S.R →+* S.R ⧸ Ideal.span {(p : S.R)}, (∀ a, f a = Ideal.Quotient.mk _ (a ^ p)) →
        ∃ e : (ModuleCat.extendScalars f).obj (ModuleCat.of S.R (QQ D c (r + 1))) ≃+ QQ D c r,
          ∀ (a : S.R) (x : QQ D c (r + 1)),
            e ((Ideal.Quotient.mk _ a : S.R ⧸ Ideal.span {(p : S.R)}) ⊗ₜ[S.R, f] x) = a • ψ x := by
  intro p _ D S G c r
  refine ⟨psi D c r, fun k x y _ hx hy => psi_cls D c (k := k) ⟨hx, hy⟩, fun f hf => ?_⟩
  let M := (ModuleCat.restrictScalars f).obj (ModuleCat.of _ (S.R ⧸ Ideal.span {(p : S.R)}))
  let toM : S.R ⧸ Ideal.span {(p : S.R)} → M := fun s => s
  let B : M →+ QQ D c (r + 1) →+ QQ D c r := bil D c r
  have hB : ∀ (a : S.R) (m : M) (n : QQ D c (r + 1)), B (a • m) n = B m (a • n) := by
    intro a m n
    obtain ⟨m', hm⟩ := Ideal.Quotient.mk_surjective (show S.R ⧸ Ideal.span {(p : S.R)} from m)
    have h1 : (show S.R ⧸ Ideal.span {(p : S.R)} from a • m) = Ideal.Quotient.mk _ (a ^ p * m') := by
      change f a * _ = _
      rw [hf, ← hm, map_mul]
    change bil D c r (show S.R ⧸ Ideal.span {(p : S.R)} from a • m) n =
      bil D c r (show S.R ⧸ Ideal.span {(p : S.R)} from m) (a • n)
    rw [h1, ← hm, bil_mk, bil_mk, psi_smul, smul_smul, mul_comm]
  let T := TensorProduct.liftAddHom B hB
  have hT : ∀ (a : S.R) (x : QQ D c (r + 1)),
      T (toM (Ideal.Quotient.mk _ a) ⊗ₜ[S.R] x) = a • psi D c r x := fun a x => by
    rw [TensorProduct.liftAddHom_tmul]
    exact bil_mk D c r a x
  have hfs : ∀ s : S.R ⧸ Ideal.span {(p : S.R)}, ∃ d, f d = s := by
    intro s
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨a, rfl⟩ := S.surj s'
    exact ⟨fontaineTheta S.R p (phiInv p S.R a), by rw [hf, map_pow, CycElem.theta_phiInv_pow]⟩
  have hone : ∀ t : TensorProduct S.R M (QQ D c (r + 1)), ∃ q, t = toM (Ideal.Quotient.mk _ 1) ⊗ₜ[S.R] q := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul s q =>
      obtain ⟨d, hd⟩ := hfs s
      refine ⟨d • q, ?_⟩
      rw [← TensorProduct.smul_tmul]
      congr 1
      exact (hd.symm.trans (mul_one (f d)).symm).trans
        (congrArg (f d * ·) (map_one (Ideal.Quotient.mk (Ideal.span {(p : S.R)}))).symm)
    | add t t' ht ht' =>
      obtain ⟨q, rfl⟩ := ht
      obtain ⟨q', rfl⟩ := ht'
      exact ⟨q + q', (TensorProduct.tmul_add _ _ _).symm⟩
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun t ht => ?_
    obtain ⟨q, rfl⟩ := hone t
    rw [hT, one_smul] at ht
    rw [psi_injective D c r (ht.trans (map_zero _).symm), TensorProduct.tmul_zero]
  have hsurj : Function.Surjective T := by
    intro y
    obtain ⟨q, rfl⟩ := psi_surjective D c r y
    exact ⟨_, (hT 1 q).trans (one_smul _ _)⟩
  exact ⟨AddEquiv.ofBijective T ⟨hinj, hsurj⟩, hT⟩
end GlobalTheory.PerfdLat
