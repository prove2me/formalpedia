-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Up.av_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:08:52.886075+00:00
-- url     : https://prove2.me/submissions/ecb53322-784e-4d9e-9802-02c7135926dc

import Definitions.hex_44.hex_ba.Def_ReciprocityTheory_DualLattices_ColengthSqMulLeProd
import Definitions.hex_42.hex_61.Def_ReciprocityTheory_DualLattices_CokernelsAgreeEquivariantly
import Definitions.hex_25.hex_3b.Def_ReciprocityTheory_DualLattices_LengthDegreeOfFrobenius
import Definitions.hex_bf.hex_91.Def_ReciprocityTheory_DualLattices_LengthDegreeOfWdetFrobenius
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Theorems.hex_c9.hex_c2.Thm_ReciprocityTheory_PGsh_Up_lat_conseq
import Theorems.hex_4e.hex_6f.Thm_ReciprocityTheory_PGsh_Up_lengthDegree_abelianVariety
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
namespace ReciprocityTheory.PGsh.Up
theorem _root_.solution (p : ℕ) [Fact p.Prime] (g : ℕ) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] [Algebra ℤ_[p] R]
    (O : Type) [CommRing O] [Algebra ℤ_[p] O] (σ : O ≃ₐ[ℤ_[p]] O) (cp : R)
    (hS : HodgeTateSetting p v R O σ cp) (H : HodgeTateDatum p g v R O σ cp) (m : ℕ) (e : Fin m → O)
    (π : Equiv.Perm (Fin m))
    (horth : ∀ i j, e i * e j = if i = j then e i else 0) (hσ : ∀ i, σ (e i) = e (π i))
    (hsT : (∑ i, H.ρ (e i)) + H.P = 1) (hPT : ∀ i, H.ρ (e i) * H.P = 0)
    (hsL : (∑ i, H.ρL (e i)) + H.PL = 1) (hPL : ∀ i, H.ρL (e i) * H.PL = 0)
    (w : Fin m) (hw : π w ≠ w) (d : ℕ)
    (hd : Nonempty (LinearMap.range (Matrix.mulVecLin (H.ρL (e (π w)))) ≃ₗ[R] (Fin d → R)))
    (hnt : ∃ c : C, 0 < v c ∧ v c < 1) (n : ℕ) (a : Fin n → C) (hinj : Function.Injective a)
    (hint : ∀ τ, v (a τ) ≤ 1) (s h : ℕ) (A : Fin n → Matrix (Fin s) (Fin h) C)
    (F : Lat v (Fin n × Fin h)) (M M' : Lat v (Fin n × Fin s)) (Mτ M'τ : Fin n → Lat v (Fin s))
    (hF : F.B = freeMat a h) (hA : ∀ τ, Function.Surjective (A τ).mulVec)
    (hM' : M'.pts = (fun w : Fin n × Fin h → C => fun y : Fin n × Fin s =>
        ∑ l, A y.1 y.2 l * w (y.1, l)) '' F.pts)
    (hMst : IsLaStable a M) (hMτ : ∀ τ, (Mτ τ).pts = projPts M.pts τ)
    (hM'τ : ∀ τ, (M'τ τ).pts = projPts M'.pts τ)
    (Nw : Type) [AddCommGroup Nw] [Module R Nw] (E : htCoker H (e w) (e (π w)) ≃ₗ[R] Nw)
    (cw : NNReal) (hNw : HasLen v R Nw cw) (hcw : cw ≤ colen M' M) :
    ((v (algebraMap R C (p : R)) : ℝ) ^ ((d : ℝ) / (p - 1))) ^ 2 * (v (discr a) : ℝ) ^ h ≤
      ((∏ τ, colen (M'τ τ) (Mτ τ) : NNReal) : ℝ) ^ 2 * (v (discr a) : ℝ) ^ s := by
  obtain ⟨k, c0, ⟨F0⟩, hc0⟩ := hNw
  have hL : HasLen v R (htCoker H (e w) (e (π w))) cw := ⟨k, c0, ⟨E.trans F0⟩, hc0⟩
  have h10 := lengthDegree_abelianVariety
  unfold PermutedCokernelLowerBoundStatement at h10
  have hU := h10 p g C v R O σ cp hS H m e π horth hσ hsT hPT hsL hPL w hw d hd cw hL
  have hlat := lat_conseq C v R hS.integers hnt n a hinj hint s h A F M M' Mτ M'τ hF hA hM'
    hMst hMτ hM'τ cw hcw
  have hlatR : (cw : ℝ) ^ 2 * (v (discr a) : ℝ) ^ h ≤
      ((∏ τ, colen (M'τ τ) (Mτ τ) : NNReal) : ℝ) ^ 2 * (v (discr a) : ℝ) ^ s := by
    exact_mod_cast hlat
  calc _ ≤ (cw : ℝ) ^ 2 * (v (discr a) : ℝ) ^ h := by gcongr
    _ ≤ _ := hlatR
end ReciprocityTheory.PGsh.Up
