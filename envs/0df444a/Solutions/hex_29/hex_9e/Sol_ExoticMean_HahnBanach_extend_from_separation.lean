-- Prove2me | solution 1 for ExoticMean.HahnBanach.extend_from_separation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:05.485728+00:00
-- url     : https://prove2.me/submissions/5d4f3b13-e455-4e45-a3f7-897bcd554dab

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open ExoticMean ExoticMean.HahnBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace ExoticMean.HahnBanach
theorem _root_.solution (e : E) (W : Submodule ℝ E)
    (hsep : ∀ c : ℝ, ∀ w ∈ W, |c| ≤ ‖c • e + w‖) :
    ∃ m : E →L[ℝ] ℝ,
      ‖m‖ ≤ 1 ∧ m e = 1 ∧ ∀ w ∈ W, m w = 0 := by
  classical
  have scalar_zero : ∀ c : ℝ, c • e ∈ W → c = 0 := by
    intro c hc
    have h := hsep c (-(c • e)) (W.neg_mem hc)
    simp only [add_neg_cancel, norm_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg c))
  let S : Submodule ℝ E :=
    { carrier := {x | ∃ c : ℝ, x - c • e ∈ W}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨c, hc⟩ ⟨d, hd⟩
        refine ⟨c + d, ?_⟩
        convert W.add_mem hc hd using 1; module
      smul_mem' := by
        rintro a x ⟨c, hc⟩
        refine ⟨a * c, ?_⟩
        convert W.smul_mem a hc using 1; module }
  let coord : S → ℝ := fun x => Classical.choose x.property
  have coord_spec (x : S) : (x : E) - coord x • e ∈ W :=
    Classical.choose_spec x.property
  have coord_eq (x : S) (c : ℝ) (hc : (x : E) - c • e ∈ W) : coord x = c := by
    have hmem : (coord x - c) • e ∈ W := by
      convert W.sub_mem hc (coord_spec x) using 1; module
    exact sub_eq_zero.mp (scalar_zero (coord x - c) hmem)
  let f : S →ₗ[ℝ] ℝ :=
    { toFun := coord
      map_add' := by
        intro x y
        change coord (x + y) = coord x + coord y
        apply coord_eq
        change (x : E) + (y : E) - (coord x + coord y) • e ∈ W
        convert W.add_mem (coord_spec x) (coord_spec y) using 1; module
      map_smul' := by
        intro a x
        change coord (a • x) = a * coord x
        apply coord_eq
        change a • (x : E) - (a * coord x) • e ∈ W
        convert W.smul_mem a (coord_spec x) using 1; module }
  have hf (x : S) : ‖f x‖ ≤ ‖x‖ := by
    have h := hsep (coord x) ((x : E) - coord x • e) (coord_spec x)
    have heq : coord x • e + ((x : E) - coord x • e) = (x : E) := by abel
    rw [heq] at h
    change ‖coord x‖ ≤ ‖(x : E)‖
    simpa only [Real.norm_eq_abs] using h
  let fC : S →L[ℝ] ℝ := f.mkContinuous 1 (fun x => by simpa using hf x)
  have hfC : ‖fC‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖f x‖ ≤ 1 * ‖x‖
    simpa using hf x
  obtain ⟨m, hm, hnorm⟩ := exists_extension_norm_eq S fC
  refine ⟨m, hnorm.le.trans hfC, ?_, ?_⟩
  · have heS : e ∈ S := ⟨1, by simp⟩
    calc
      m e = fC ⟨e, heS⟩ := hm ⟨e, heS⟩
      _ = coord ⟨e, heS⟩ := rfl
      _ = 1 := coord_eq _ 1 (by simp)
  · intro w hw
    have hwS : w ∈ S := ⟨0, by simpa using hw⟩
    calc
      m w = fC ⟨w, hwS⟩ := hm ⟨w, hwS⟩
      _ = coord ⟨w, hwS⟩ := rfl
      _ = 0 := coord_eq _ 0 (by simpa using hw)
end ExoticMean.HahnBanach
