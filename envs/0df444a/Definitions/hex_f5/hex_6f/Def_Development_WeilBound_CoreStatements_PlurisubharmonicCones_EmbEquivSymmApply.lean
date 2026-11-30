-- Prove2me | Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:40.549424+00:00
-- url     : https://prove2.me/theorems/f56f832a-7622-5b96-bef3-615dc479b612
-- title:
--   Emb Equiv Symm Apply
-- statement:
--   Definitions and structural lemmas for Emb Equiv Symm Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
namespace LevelTowerAlt
section Emb
variable {E : Type} [Field E] [NumberField E]
theorem exists_mul_eq_nat {a : 𝓞 E} (h : a ≠ 0) : ∃ (n : ℕ) (c : 𝓞 E), n ≠ 0 ∧ c * a = n := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
  refine ⟨_, c, ?_, hc⟩
  rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact h
theorem emb_inj (s : 𝓞 E →+* ℂ) : Function.Injective s := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h
  obtain ⟨n, c, hn, hc⟩ := exists_mul_eq_nat h
  have h1 := congrArg s hc
  rw [map_mul, ha, mul_zero, map_natCast] at h1
  exact hn (by exact_mod_cast h1.symm)
def extE (s : 𝓞 E →+* ℂ) : E →+* ℂ := IsFractionRing.lift (emb_inj s)
theorem extE_apply (s : 𝓞 E →+* ℂ) (a : 𝓞 E) : extE s (algebraMap (𝓞 E) E a) = s a :=
  IsFractionRing.lift_algebraMap (emb_inj s) a
theorem extE_comp (s : 𝓞 E →+* ℂ) : (extE s).comp (algebraMap (𝓞 E) E) = s := RingHom.ext (extE_apply s)
variable (E) in

def embEquiv : (E →+* ℂ) ≃ (𝓞 E →+* ℂ) where
  toFun t := t.comp (algebraMap (𝓞 E) E)
  invFun := extE
  left_inv t := IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (extE_comp (t.comp (algebraMap (𝓞 E) E)))
  right_inv := extE_comp
instance fintypeEmb : Fintype (𝓞 E →+* ℂ) := Fintype.ofEquiv _ (embEquiv E)
omit [NumberField E] in
theorem cj_cj (s : 𝓞 E →+* ℂ) : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp s) = s :=
  RingHom.ext fun _ => Complex.conj_conj _
variable (E) in

def cjEquiv : (𝓞 E →+* ℂ) ≃ (𝓞 E →+* ℂ) where
  toFun s := (starRingEnd ℂ).comp s
  invFun s := (starRingEnd ℂ).comp s
  left_inv := cj_cj
  right_inv := cj_cj
variable {W : Type} [AddCommGroup W] [Module ℂ W]
theorem emb_uniq {w : (𝓞 E →+* ℂ) → W} (h : ∀ a, ∑ s : 𝓞 E →+* ℂ, s a • w s = 0) (s : 𝓞 E →+* ℂ) :
    w s = 0 := by
  have hli : LinearIndependent ℂ (fun t : 𝓞 E →+* ℂ => ((t : 𝓞 E →* ℂ) : 𝓞 E → ℂ)) :=
    (linearIndependent_monoidHom (𝓞 E) ℂ).comp (fun t : 𝓞 E →+* ℂ => (t : 𝓞 E →* ℂ))
      (fun t t' htt => RingHom.ext fun a => DFunLike.congr_fun htt a)
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  refine Fintype.linearIndependent_iff.mp hli (fun t => φ (w t)) ?_ s
  funext a
  have h1 := congrArg φ (h a)
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, MonoidHom.coe_coe]
  rw [← h1]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _
variable (E) in
theorem exists_coef : ∃ d : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → (𝓞 E →+* ℂ) → ℂ, ∀ a j,
    (((RingOfIntegers.basis E).repr a j : ℤ) : ℂ) = ∑ s : 𝓞 E →+* ℂ, s a * d j s := by
  classical
  let b := RingOfIntegers.basis E
  let M : Matrix (𝓞 E →+* ℂ) (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) ℂ := fun s j => s (b j)
  have hs : ∀ (s : 𝓞 E →+* ℂ) (a : 𝓞 E), s a = ∑ j, ((b.repr a j : ℤ) : ℂ) * s (b j) := by
    intro s a
    conv_lhs => rw [← b.sum_repr a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast]
  have hexp : ∀ (w : (𝓞 E →+* ℂ) → ℂ) (a : 𝓞 E),
      ∑ t : 𝓞 E →+* ℂ, t a * w t = ∑ j, ((b.repr a j : ℤ) : ℂ) * (w ᵥ* M) j := by
    intro w a
    simp only [Matrix.vecMul, dotProduct, M, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hs t a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hinj : Function.Injective (Matrix.vecMulLinear M) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hw' : w ᵥ* M = 0 := hw
    funext t
    refine emb_uniq (W := ℂ) (w := w) (fun a => ?_) t
    simp only [smul_eq_mul]
    rw [hexp, hw']
    simp
  have hcard : Module.finrank ℂ ((𝓞 E →+* ℂ) → ℂ) =
      Module.finrank ℂ (Module.Free.ChooseBasisIndex ℤ (𝓞 E) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      ← Module.finrank_eq_card_basis b, RingOfIntegers.rank, ← NumberField.Embeddings.card E ℂ]
    convert (Fintype.card_congr (embEquiv E)).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).mp hinj
  refine ⟨fun j => (hsurj (Pi.single j 1)).choose, fun a j => ?_⟩
  have hd : (hsurj (Pi.single j 1)).choose ᵥ* M = Pi.single j 1 := (hsurj (Pi.single j 1)).choose_spec
  rw [hexp, hd]
  simp [Pi.single_apply, b]
def coef (j : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) (s : 𝓞 E →+* ℂ) : ℂ := (exists_coef E).choose j s
variable (ρ : 𝓞 E →+* Module.End ℂ W)
def proj (s : 𝓞 E →+* ℂ) : Module.End ℂ W := ∑ j, coef j s • ρ (RingOfIntegers.basis E j)
variable {ρ}
variable (ρ)
end Emb
section Riem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
theorem ip_add_right (x y y' : Fin g → ℂ) : R.ip x (y + y') = R.ip x y + R.ip x y' :=
  add_dotProduct _ _ _
theorem ip_smul_right (c : ℂ) (x y : Fin g → ℂ) : R.ip x (c • y) = c * R.ip x y :=
  smul_dotProduct _ _ _
theorem ip_add_left (x x' y : Fin g → ℂ) : R.ip (x + x') y = R.ip x y + R.ip x' y := by
  simp only [RiemLat.ip, star_add, Matrix.mulVec_add, dotProduct_add]
theorem ip_smul_left (c : ℂ) (x y : Fin g → ℂ) : R.ip (c • x) y = conj c * R.ip x y := by
  simp only [RiemLat.ip, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RCLike.star_def]
def ipR (x : Fin g → ℂ) : (Fin g → ℂ) →ₗ[ℂ] ℂ where
  toFun := R.ip x
  map_add' := ip_add_right R x
  map_smul' c y := ip_smul_right R c x y
def imB : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (R.ip x y).im)
    (fun x x' y => by rw [ip_add_left, Complex.add_im])
    (fun c x y => by rw [← Complex.coe_smul, ip_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul, smul_eq_mul])
    (fun x y y' => by rw [ip_add_right, Complex.add_im])
    (fun c x y => by rw [← Complex.coe_smul, ip_smul_right, Complex.im_ofReal_mul, smul_eq_mul])
end Riem
end LevelTowerAlt


