-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_prepare_tagged_normalized
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T12:00:54.01528+00:00
-- url     : https://prove2.me/submissions/c0a42a8f-63d1-46d7-8b49-590ba592ac35
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_d5.hex_1c.Def_QAlgorithms_Defs_Hamiltonian
import Theorems.hex_16.hex_f6.Thm_QuantumLTF_Membership_Supplement_qht_amplification_odd_polynomial
import Theorems.hex_62.hex_27.Thm_QuantumLTF_Membership_Supplement_qht_projected_tagged_proposal
import Theorems.hex_7d.hex_a7.Thm_QuantumLTF_Membership_Supplement_qht_tagged_amplification_compiler

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Thm49Primitives Polynomial QuantumLTF.Membership.Supplement
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
private def appendSplit (N a : ℕ) : Qubits (N+a) ≃ Qubits N × Qubits a where
  toFun z := (z ∘ Fin.castAddEmb a, fun j => z (Fin.natAdd N j))
  invFun u := Fin.append u.1 u.2
  left_inv z := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv u := by
    apply Prod.ext
    · funext j
      exact Fin.append_left _ _ _
    · funext j
      exact Fin.append_right _ _ _

private theorem tagged_norm_sq (q a k : ℕ) (u : EuclideanSpace ℂ (Qubits q)) :
    let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
      if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
        u (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
    ‖tagged‖^2 = ‖u‖^2 := by
  classical
  intro tagged
  let z₀ : Qubits a := fun _ => false
  let e := (appendSplit q (q+a)).trans
    (Equiv.prodCongr (Equiv.refl (Qubits q)) (appendSplit q a))
  have entry (r x : Qubits q) (y : Qubits a) :
      ‖tagged (e.symm (r,x,y))‖^2 =
        if r = natToBits q k then (if y = z₀ then ‖u x‖^2 else 0) else 0 := by
    change ‖(if Fin.append r (Fin.append x y) ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, Fin.append r (Fin.append x y) (Fin.natAdd q (Fin.natAdd q j)) = false)
          then u (fun j => Fin.append r (Fin.append x y) (Fin.natAdd q (j.castAdd a))) else 0)‖^2 = _
    have hr : Fin.append r (Fin.append x y) ∘ Fin.castAddEmb (q+a) = r := by
      funext j
      exact Fin.append_left _ _ _
    rw [hr]
    simp only [Fin.append_right, Fin.append_left]
    have hy : (∀ j : Fin a, y j = false) ↔ y = z₀ :=
      ⟨fun h => funext h, fun h j => congrFun h j⟩
    by_cases hr : r = natToBits q k <;> by_cases hy' : y = z₀ <;>
      simp [hr,hy',hy,z₀]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp e.symm (fun i => ‖tagged i‖^2), Fintype.sum_prod_type]
  change (∑ r : Qubits q, ∑ xy : Qubits q × Qubits a, ‖tagged (e.symm (r,xy))‖^2) = _
  simp_rw [Fintype.sum_prod_type, entry]
  rw [Finset.sum_eq_single (natToBits q k)]
  · simp
  · intro r _ hr
    simp [hr]
  · simp


theorem oscillator_amplification_degree {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ (m : ℕ) (p : ℝ[X]),
        ((2*m+1:ℕ):ℝ) ≤ C*Real.log (1/δ) ∧ p.natDegree = 2*m+1 ∧
        HasParity (p.map Complex.ofRealHom) (2*m+1) ∧
        (∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval x| ≤ 1) ∧
        ∀ x ∈ Set.Icc b 1, 1-p.eval x ≤ δ^2/2048 := by
  let r := (1-b^2)/(1-b^2/4)
  have HB : b^2 < 1 := by nlinarith
  have hr₀ : 0 < r := by dsimp [r]; exact div_pos (by linarith) (by linarith)
  have hr₁ : r < 1 := by
    unfold r
    rw [div_lt_one (show 0 < 1-b^2/4 by linarith)]
    nlinarith
  let α := -Real.log r
  have hα : 0 < α := neg_pos.mpr (Real.log_neg hr₀ hr₁)
  let A := Real.log (4096/b)
  let ℓ := Real.log 2
  have hℓ : 0 < ℓ := Real.log_pos (by norm_num)
  have hA : 0 < A := Real.log_pos ((one_lt_div hb).mpr (by linarith))
  let C := (2/α)*(A/ℓ+2)+3/ℓ
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro δ hδ hδ₁
  let L := Real.log (1/δ)
  have hL : ℓ ≤ L := Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith))
  let n := (A+2*L)/α
  have hn : 0 ≤ n := by unfold n; have := hℓ.trans_le hL; positivity
  let m := ⌈n⌉₊
  obtain ⟨p,hp,hpar,hbd,ha⟩ := qht_amplification_odd_polynomial m
  refine ⟨m,p,?_,hp,hpar,hbd,?_⟩
  · have hm := Nat.ceil_lt_add_one hn
    have H₀ : 1 ≤ L/ℓ := (one_le_div hℓ).mpr hL
    have H₁ : A ≤ (A/ℓ)*L := by
      have H' := mul_le_mul_of_nonneg_left H₀ hA.le
      linarith only [show A*(L/ℓ) = A/ℓ*L by ring,H']
    have H₂ : 3 ≤ 3/ℓ*L := by
      have H' := mul_le_mul_of_nonneg_left H₀ (show (0:ℝ) ≤ 3 by norm_num)
      linarith only [show 3*(L/ℓ) = 3/ℓ*L by ring,H']
    have H₃ : (2/α)*(A+2*L) ≤ (2/α)*(A/ℓ*L+2*L) :=
      mul_le_mul_of_nonneg_left (add_le_add_left H₁ _) (by positivity)
    push_cast
    change 2*(m:ℝ)+1 ≤ C*L
    calc
      _ ≤ 2*(n+1)+1 := by change (m:ℝ) < n+1 at hm; linarith
      _ = (2/α)*(A+2*L)+3 := by unfold n; ring
      _ ≤ (2/α)*(A/ℓ*L+2*L)+3/ℓ*L := add_le_add H₃ H₂
      _ = _ := by unfold C; ring
  · intro x hx
    apply (ha hb hx.1 hx.2).trans
    have H := Nat.le_ceil n
    change n ≤ (m:ℝ) at H
    have H' : (A+2*L) ≤ (m:ℝ)*α := by
      apply (div_le_iff₀ hα).mp
      exact H
    have expH : r^m ≤ Real.exp (-(A+2*L)) := calc
      _ = Real.exp ((m:ℝ)*Real.log r) := by rw [Real.exp_nat_mul,Real.exp_log hr₀]
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold α at H'; linarith)
    have hE : Real.exp (-(A+2*L)) = b/4096*δ^2 := by
      unfold A L
      rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (by positivity : 0 < 4096/b),
        show -(2*Real.log (1/δ)) = -((2:ℕ)*Real.log (1/δ)) by norm_num,
        Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity : 0 < 1/δ)]
      field_simp [hδ.ne',hb.ne']
    rw [hE] at expH
    have hh := mul_le_mul_of_nonneg_left expH (show 0 ≤ 2/b by positivity)
    change 2/b*r^m ≤ _
    calc
      _ ≤ (2/b)*(b/4096*δ^2) := hh
      _ = _ := by field_simp [hb.ne'] <;> ring

theorem oscillator_amplified_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v w a : E) (hv : ‖v‖ = 1) (ha : ‖a‖ = 1)
    {b ε μ : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (hε' : ε < b)
    (hμ : 0 ≤ μ) (hw : ‖w-(b:ℂ) • v‖ ≤ ε)
    (hoverlap : 1-μ ≤ (⟪a, ((‖w‖:ℂ)⁻¹) • w⟫_ℂ).re) :
    ‖a-v‖ ≤ Real.sqrt (2*μ) + 2*ε/b := by
  let s := ‖w‖
  let u := ((s:ℂ)⁻¹) • w
  have hnorm : ‖(b:ℂ) • v‖ = b := by rw [norm_smul, hv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,mul_one]
  have hsb : |s-b| ≤ ε := by
    have H := abs_norm_sub_norm_le w ((b:ℂ) • v)
    rw [hnorm] at H
    exact H.trans hw
  have hs : 0 < s := by linarith [(abs_le.mp hsb).1]
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact inv_mul_cancel₀ hs.ne'
  have hu' : ‖a-u‖ ≤ Real.sqrt (2*μ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ), ha, hu, Real.sq_sqrt (by positivity)]
    change 1^2-2*(⟪a,u⟫_ℂ).re+1^2 ≤ _
    exact (by linarith : 1^2-2*(⟪a,u⟫_ℂ).re+1^2 ≤ 2*μ)
  have he : u-v = ((b:ℂ)⁻¹) • (((b-s:ℝ):ℂ) • u + (w-(b:ℂ) • v)) := by
    have H : (s:ℂ) • u = w := by
      change (s:ℂ) • (((s:ℂ)⁻¹) • w) = w
      rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'),one_smul]
    apply (smul_right_injective E (Complex.ofReal_ne_zero.mpr hb.ne'))
    change (b:ℂ) • (u-v) = (b:ℂ) • (((b:ℂ)⁻¹) • _)
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'),one_smul,
      Complex.ofReal_sub,sub_smul, H,smul_sub]
    abel
  have huv : ‖u-v‖ ≤ 2*ε/b := by
    rw [he,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
    apply (norm_add_le _ _).trans
    rw [norm_smul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    linarith
  calc
    ‖a-v‖ = ‖(a-u)+(u-v)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖a-u‖+‖u-v‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hu' huv

private theorem tag_norm (q a k : ℕ) (u : EuclideanSpace ℂ (Qubits q)) :
    ‖qhtTagOutput q a k u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (tagged_norm_sq q a k u)

private theorem tag_smul (q a k : ℕ) (r : ℂ) (u : EuclideanSpace ℂ (Qubits q)) :
    qhtTagOutput q a k (r • u) = r • qhtTagOutput q a k u := by
  ext z
  change (if _ then r*u _ else 0) = r*(if _ then u _ else 0)
  split_ifs <;> simp

private theorem tag_sub (q a k : ℕ) (u v : EuclideanSpace ℂ (Qubits q)) :
    qhtTagOutput q a k (u-v) = qhtTagOutput q a k u - qhtTagOutput q a k v := by
  ext z
  change (if _ then u _ - v _ else 0) = (if _ then u _ else 0) - (if _ then v _ else 0)
  split_ifs <;> simp

private theorem tag_output_support {q a : ℕ} (C : Circuit gates12 (q+(q+a)))
    (hC : qhtPreservesTag C) (k : ℕ) (z : Qubits (q+(q+a)))
    (hz : z ∘ Fin.castAddEmb (q+a) ≠ natToBits q k) :
    act C.unitary (qhtTagInput q a k) z = 0 := by
  let e := Fin.append (natToBits q k) (fun _ : Fin (q+a) => false)
  have he : e ∘ Fin.castAddEmb (q+a) = natToBits q k := by
    funext j
    exact Fin.append_left _ _ _
  have H := hC z e (by rwa [he])
  classical
  change (∑ x, C.unitary z x * (ket e : EuclideanSpace ℂ _) x) = 0
  simpa [ket,mul_ite] using H

theorem solution :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ P : Circuit gates12 (q+(q+a)),
          (P.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ k : Fin D,
            let input := qhtTagInput q a k
            let tagged := qhtTagOutput q a k (discreteHermiteKet q k)
            (∃ v : EuclideanSpace ℂ (Qubits (q+(q+a))),
              ‖v‖ = 1 ∧ tagged = (‖tagged‖ : ℂ) • v ∧
              ‖act P.unitary input - v‖ ≤ δ/8) ∧
            ∀ z : Qubits (q+(q+a)), z ∘ Fin.castAddEmb (q+a) ≠ natToBits q k →
              act P.unitary input z = 0 := by
  obtain ⟨Cg,Cp,b,hCg,hCp,hb,hb₁,hprep⟩ := qht_projected_tagged_proposal
  obtain ⟨K,hK,hcomp⟩ := qht_tagged_amplification_compiler
  obtain ⟨J,hJ,hpolynomial⟩ := oscillator_amplification_degree (b := b/2) (by positivity) (by linarith)
  refine ⟨Cg,K*Cp*J,hCg,by positivity,?_⟩
  intro D q hD hDq δ hδ hδ₁ hlog hgrid
  obtain ⟨a,A,hA,hAs,hGood⟩ := hprep D q hD hDq δ hδ hδ₁ hlog hgrid
  obtain ⟨m,p,hm,hp,hpar,hbd,ha⟩ := hpolynomial δ hδ hδ₁
  obtain ⟨a₀,hP_thm⟩ := hcomp q a A hA m p hp hpar hbd
  refine ⟨a₀,?_⟩
  intro a' hActive
  obtain ⟨P,hP,hPtag,hoverlap⟩ := hP_thm a' hActive
  refine ⟨P,?_,?_⟩
  · have hm' : (m:ℝ)+1 ≤ J*Real.log (1/δ) := by
      have H : ((m:ℝ)+1) ≤ (((2*m+1:ℕ):ℝ)) := by
        exact_mod_cast (show m+1 ≤ 2*m+1 by omega)
      exact H.trans hm
    have hg : 0 ≤ Real.log ((2:ℝ)^q) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have hpos : 0 < Real.log (1/δ) := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
    calc
      _ ≤ K*(m+1)*(A.size+2*q+a+1) := hP
      _ ≤ K*(J*Real.log (1/δ))*(Cp*Real.log ((2:ℝ)^q)^3) := by
        have H : ((A.size:ℝ)+2*q+a+1) ≤ Cp*Real.log ((2:ℝ)^q)^3 := by exact_mod_cast hAs
        exact mul_le_mul (mul_le_mul_of_nonneg_left hm' hK.le) H (by positivity) (by positivity)
      _ = _ := by ring
  · intro k input tagged
    refine ⟨?_,fun z hz => tag_output_support P hPtag k z hz⟩
    obtain ⟨u,s,hs,hu,huRel,hgoodNorm,hgoodClose⟩ := hGood k
    let V := qhtTagOutput q a' k u
    let W := qhtTagOutput q a' k (qhtGoodSamples A k)
    let X := act P.unitary input
    have hV : ‖V‖ = 1 := (tag_norm q a' k u).trans hu
    have hX : ‖X‖ = 1 := by
      unfold X input qhtTagInput
      rw [act_norm_of_mem_unitaryGroup (circuit_unitary_mem_unitaryGroup P)]
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.norm_sq_eq]
      simp [ket,Pi.single_apply,apply_ite]
    have hW : ‖W‖ = ‖qhtGoodSamples A k‖ := tag_norm q a' k _
    have hWclose : ‖W-(s:ℂ) • V‖ ≤ b*δ/64 := by
      unfold W V
      rw [← tag_smul,← tag_sub,tag_norm]
      exact hgoodClose
    have hε : 0 ≤ b*δ/64 := by positivity
    have hεs : b*δ/64 < s := by nlinarith
    have hss : 0 < s := hb.trans_le hs
    have hgap : b/2 ≤ ‖qhtGoodSamples A k‖ := by
      have h := abs_norm_sub_norm_le W ((s:ℂ) • V)
      rw [norm_smul,hV,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hss,hW] at h
      have h' := (abs_le.mp (h.trans hWclose)).1
      nlinarith
    have hPos : 0 < ‖qhtGoodSamples A k‖ := (by positivity : 0 < b/2).trans_le hgap
    have H := hoverlap k (k.isLt.trans_le hDq) hPos
    have hReal : 1-δ^2/2048 ≤ (⟪X, ((‖W‖:ℂ)⁻¹) • W⟫_ℂ).re := by
      rw [hW,← tag_smul q a' k]
      change 1-δ^2/2048 ≤
        (⟪act P.unitary (qhtTagInput q a' k),
          qhtTagOutput q a' k (((‖qhtGoodSamples A k‖:ℂ)⁻¹) • qhtGoodSamples A k)⟫_ℂ).re
      rw [H]
      linarith only [ha _ ⟨hgap,hgoodNorm⟩]
    have hClose := oscillator_amplified_distance V W X hV hX hss hε hεs
      (show 0 ≤ δ^2/2048 by positivity) hWclose hReal
    refine ⟨V,hV,?_,?_⟩
    · change qhtTagOutput q a' k (discreteHermiteKet q k) = _ • V
      rw [tag_norm]
      have H := congrArg (qhtTagOutput q a' k) huRel
      rw [tag_smul] at H
      exact H
    · have hδeq : Real.sqrt (2*(δ^2/2048)) = δ/32 := by
        rw [show 2*(δ^2/2048) = (δ/32)^2 by ring,Real.sqrt_sq (by positivity)]
      have hεeq : 2*(b*δ/64)/s ≤ δ/32 := by
        apply (div_le_iff₀ hss).mpr
        have h := mul_le_mul_of_nonneg_right hs hδ.le
        linarith
      exact hClose.trans (by rw [hδeq]; linarith)
