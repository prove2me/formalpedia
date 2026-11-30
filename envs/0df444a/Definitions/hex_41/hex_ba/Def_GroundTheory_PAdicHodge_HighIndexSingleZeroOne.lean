-- Prove2me | Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
-- name    : GroundTheory_PAdicHodge_HighIndexSingleZeroOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:35.765088+00:00
-- url     : https://prove2.me/theorems/41ba2fb7-ea30-469d-ab25-38fb872b00ee
-- title:
--   High Index Single Zero One
-- statement:
--   Definitions and structural lemmas for High Index Single Zero One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_25.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_neg
import Theorems.hex_ba.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_smul
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_89.hex_e5.Thm_GroundTheory_PAdicHodge_Laurent_add_cmul
import Theorems.hex_07.hex_ae.Thm_GroundTheory_PAdicHodge_Laurent_cmul_add
import Theorems.hex_97.hex_b1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_assoc
import Theorems.hex_35.hex_41.Thm_GroundTheory_PAdicHodge_Laurent_cmul_comm
import Theorems.hex_63.hex_f1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_zero_one
import Theorems.hex_a8.hex_7a.Thm_GroundTheory_PAdicHodge_Laurent_cmul_smul
import Theorems.hex_54.hex_93.Thm_GroundTheory_PAdicHodge_Laurent_cmul_zero
import Theorems.hex_ee.hex_1c.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_zero
import Theorems.hex_24.hex_25.Thm_GroundTheory_PAdicHodge_Laurent_single_zero_one_cmul
import Theorems.hex_b1.hex_ce.Thm_GroundTheory_PAdicHodge_Laurent_smul_cmul
import Theorems.hex_6a.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_zero_cmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
theorem Laurent.convergesAt_single {K : Type*} [NontriviallyNormedField K] (n₀ : ℤ) (k : K)
    (ρ : ℝ) : ConvergesAt (Pi.single n₀ k) ρ := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Set.finite_singleton n₀).compl_mem_cofinite] with n hn
  simp [Pi.single_apply, show n ≠ n₀ from hn]
@[ext]
structure AnnulusRing (I : Set ℝ) where

  coeff : ℤ → K
  convergesAt' : ∀ ρ ∈ I, 0 < ρ → ConvergesAt coeff ρ
@[ext]
structure Robba where

  coeff : ℤ → K
  exists_convergesAt' : ∃ r < 1, ∀ ρ, r ≤ ρ → ρ < 1 → 0 < ρ → ConvergesAt coeff ρ
variable {K}
namespace AnnulusRing
variable {I : Set ℝ}
theorem convergesAt (f : AnnulusRing K I) {ρ : ℝ} (hρ : ρ ∈ I) (hρ0 : 0 < ρ) :
    ConvergesAt f.coeff ρ :=
  f.convergesAt' ρ hρ hρ0
theorem coeff_injective : Function.Injective (coeff : AnnulusRing K I → ℤ → K) :=
  fun _ _ h => AnnulusRing.ext h
instance : Zero (AnnulusRing K I) := ⟨⟨0, fun _ _ _ => convergesAt_zero⟩⟩
instance : One (AnnulusRing K I) := ⟨⟨Pi.single 0 1, fun ρ _ _ => convergesAt_single 0 1 ρ⟩⟩
instance : Add (AnnulusRing K I) :=
  ⟨fun f g => ⟨f.coeff + g.coeff, fun ρ h h0 => (f.convergesAt h h0).add h0 (g.convergesAt h h0)⟩⟩
instance : Neg (AnnulusRing K I) := ⟨fun f => ⟨-f.coeff, fun ρ h h0 => (f.convergesAt h h0).neg⟩⟩
instance : Sub (AnnulusRing K I) :=
  ⟨fun f g => ⟨f.coeff - g.coeff, fun ρ h h0 => (f.convergesAt h h0).sub h0 (g.convergesAt h h0)⟩⟩
instance : SMul K (AnnulusRing K I) :=
  ⟨fun k f => ⟨k • f.coeff, fun ρ h h0 => (f.convergesAt h h0).smul k⟩⟩
instance : SMul ℕ (AnnulusRing K I) :=
  ⟨fun k f => ⟨k • f.coeff, fun ρ h h0 => by
    simpa [ConvergesAt, nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K] using
      (f.convergesAt h h0).smul (k : K)⟩⟩
instance : SMul ℤ (AnnulusRing K I) :=
  ⟨fun k f => ⟨k • f.coeff, fun ρ h h0 => by
    simpa [ConvergesAt, zsmul_eq_mul, ← Int.cast_smul_eq_zsmul K] using
      (f.convergesAt h h0).smul (k : K)⟩⟩
instance : Mul (AnnulusRing K I) :=
  ⟨fun f g => ⟨cmul f.coeff g.coeff, fun ρ h h0 => (f.convergesAt h h0).cmul h0 (g.convergesAt h h0)⟩⟩
@[simp] theorem coeff_zero : (0 : AnnulusRing K I).coeff = 0 := rfl
@[simp] theorem coeff_one : (1 : AnnulusRing K I).coeff = Pi.single 0 1 := rfl
@[simp] theorem coeff_add (f g : AnnulusRing K I) : (f + g).coeff = f.coeff + g.coeff := rfl
@[simp] theorem coeff_neg (f : AnnulusRing K I) : (-f).coeff = -f.coeff := rfl
@[simp] theorem coeff_sub (f g : AnnulusRing K I) : (f - g).coeff = f.coeff - g.coeff := rfl
@[simp] theorem coeff_smul (k : K) (f : AnnulusRing K I) : (k • f).coeff = k • f.coeff := rfl
@[simp] theorem coeff_nsmul (k : ℕ) (f : AnnulusRing K I) : (k • f).coeff = k • f.coeff := rfl
@[simp] theorem coeff_zsmul (k : ℤ) (f : AnnulusRing K I) : (k • f).coeff = k • f.coeff := rfl
instance : AddCommGroup (AnnulusRing K I) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
variable [hI : Fact (∃ ρ ∈ I, 0 < ρ)]
def radius (I : Set ℝ) [hI : Fact (∃ ρ ∈ I, 0 < ρ)] : ℝ := hI.out.choose
theorem radius_mem : radius I ∈ I := hI.out.choose_spec.1
theorem radius_pos : 0 < radius I := hI.out.choose_spec.2
theorem conv (f : AnnulusRing K I) : ConvergesAt f.coeff (radius I) :=
  f.convergesAt radius_mem radius_pos
instance : CommRing (AnnulusRing K I) :=
  { (inferInstance : AddCommGroup (AnnulusRing K I)) with
    mul_assoc := fun f g h => AnnulusRing.ext (cmul_assoc radius_pos f.conv g.conv h.conv)
    one_mul := fun f => AnnulusRing.ext (single_zero_one_cmul f.coeff)
    mul_one := fun f => AnnulusRing.ext (cmul_single_zero_one f.coeff)
    left_distrib := fun f g h => AnnulusRing.ext (cmul_add radius_pos f.conv g.conv h.conv)
    right_distrib := fun f g h => AnnulusRing.ext (add_cmul radius_pos f.conv g.conv h.conv)
    zero_mul := fun f => AnnulusRing.ext (zero_cmul f.coeff)
    mul_zero := fun f => AnnulusRing.ext (cmul_zero f.coeff)
    mul_comm := fun f g => AnnulusRing.ext (cmul_comm f.coeff g.coeff) }
def coeffHom : AnnulusRing K I →+ (ℤ → K) where
  toFun := coeff
  map_zero' := rfl
  map_add' _ _ := rfl
instance : Module K (AnnulusRing K I) :=
  Function.Injective.module K coeffHom coeff_injective fun _ _ => rfl
instance : Algebra K (AnnulusRing K I) :=
  Algebra.ofModule (fun k f g => AnnulusRing.ext (smul_cmul k f.coeff g.coeff))
    (fun k f g => AnnulusRing.ext (cmul_smul k f.coeff g.coeff))
def T : AnnulusRing K I := ⟨Pi.single 1 1, fun ρ _ _ => convergesAt_single 1 1 ρ⟩
def restrict {J : Set ℝ} [Fact (∃ ρ ∈ J, 0 < ρ)] (hJ : J ⊆ I) : AnnulusRing K I →ₐ[K] AnnulusRing K J where
  toFun f := ⟨f.coeff, fun ρ h h0 => f.convergesAt (hJ h) h0⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[simp] theorem coeff_restrict {J : Set ℝ} [Fact (∃ ρ ∈ J, 0 < ρ)] (hJ : J ⊆ I)
    (f : AnnulusRing K I) : (restrict hJ f).coeff = f.coeff := rfl
end AnnulusRing
abbrev AnnulusRing.halfOpen (K : Type*) [NontriviallyNormedField K] (r : ℝ) :=
  AnnulusRing K (Set.Ico r 1)
instance AnnulusRing.fact_ico {r : ℝ} [hr : Fact (r < 1)] : Fact (∃ ρ ∈ Set.Ico r 1, 0 < ρ) :=
  ⟨⟨max r (1 / 2), ⟨le_max_left _ _, max_lt hr.out (by norm_num)⟩,
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)⟩⟩
namespace Robba
theorem coeff_injective : Function.Injective (coeff : Robba K → ℤ → K) :=
  fun _ _ h => Robba.ext h
theorem exists_common (f g : Robba K) : ∃ r, 0 < r ∧ r < 1 ∧ ∀ ρ, r ≤ ρ → ρ < 1 →
    ConvergesAt f.coeff ρ ∧ ConvergesAt g.coeff ρ := by
  obtain ⟨r₁, hr₁, h₁⟩ := f.exists_convergesAt'
  obtain ⟨r₂, hr₂, h₂⟩ := g.exists_convergesAt'
  refine ⟨max (max r₁ r₂) (1 / 2), by positivity, max_lt (max_lt hr₁ hr₂) (by norm_num),
    fun ρ hρ hρ1 => ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hρ)
  exact ⟨h₁ ρ ((le_max_left _ _).trans ((le_max_left _ _).trans hρ)) hρ1 hρ0,
    h₂ ρ ((le_max_right _ _).trans ((le_max_left _ _).trans hρ)) hρ1 hρ0⟩
theorem exists_common₃ (f g h : Robba K) : ∃ ρ, 0 < ρ ∧ ConvergesAt f.coeff ρ ∧
    ConvergesAt g.coeff ρ ∧ ConvergesAt h.coeff ρ := by
  obtain ⟨r, hr0, hr1, hfg⟩ := exists_common f g
  obtain ⟨s, hs0, hs1, hgh⟩ := exists_common g h
  refine ⟨max r s, lt_max_of_lt_left hr0, (hfg _ (le_max_left _ _) (max_lt hr1 hs1)).1,
    (hfg _ (le_max_left _ _) (max_lt hr1 hs1)).2, (hgh _ (le_max_right _ _) (max_lt hr1 hs1)).2⟩
instance : Zero (Robba K) := ⟨⟨0, ⟨0, one_pos, fun _ _ _ _ => convergesAt_zero⟩⟩⟩
instance : One (Robba K) := ⟨⟨Pi.single 0 1, ⟨0, one_pos, fun ρ _ _ _ => convergesAt_single 0 1 ρ⟩⟩⟩
instance : Add (Robba K) :=
  ⟨fun f g => ⟨f.coeff + g.coeff, by
    obtain ⟨r, hr0, hr1, h⟩ := exists_common f g
    exact ⟨r, hr1, fun ρ h1 h2 h3 => (h ρ h1 h2).1.add h3 (h ρ h1 h2).2⟩⟩⟩
instance : Neg (Robba K) :=
  ⟨fun f => ⟨-f.coeff, by
    obtain ⟨r, hr, h⟩ := f.exists_convergesAt'
    exact ⟨r, hr, fun ρ h1 h2 h3 => (h ρ h1 h2 h3).neg⟩⟩⟩
instance : Sub (Robba K) :=
  ⟨fun f g => ⟨f.coeff - g.coeff, by
    obtain ⟨r, hr0, hr1, h⟩ := exists_common f g
    exact ⟨r, hr1, fun ρ h1 h2 h3 => (h ρ h1 h2).1.sub h3 (h ρ h1 h2).2⟩⟩⟩
instance : SMul K (Robba K) :=
  ⟨fun k f => ⟨k • f.coeff, by
    obtain ⟨r, hr, h⟩ := f.exists_convergesAt'
    exact ⟨r, hr, fun ρ h1 h2 h3 => (h ρ h1 h2 h3).smul k⟩⟩⟩
instance : SMul ℕ (Robba K) :=
  ⟨fun k f => ⟨k • f.coeff, by
    obtain ⟨r, hr, h⟩ := f.exists_convergesAt'
    exact ⟨r, hr, fun ρ h1 h2 h3 => by
      simpa [ConvergesAt, nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K] using
        (h ρ h1 h2 h3).smul (k : K)⟩⟩⟩
instance : SMul ℤ (Robba K) :=
  ⟨fun k f => ⟨k • f.coeff, by
    obtain ⟨r, hr, h⟩ := f.exists_convergesAt'
    exact ⟨r, hr, fun ρ h1 h2 h3 => by
      simpa [ConvergesAt, zsmul_eq_mul, ← Int.cast_smul_eq_zsmul K] using
        (h ρ h1 h2 h3).smul (k : K)⟩⟩⟩
instance : Mul (Robba K) :=
  ⟨fun f g => ⟨cmul f.coeff g.coeff, by
    obtain ⟨r, hr0, hr1, h⟩ := exists_common f g
    exact ⟨r, hr1, fun ρ h1 h2 h3 => (h ρ h1 h2).1.cmul h3 (h ρ h1 h2).2⟩⟩⟩
@[simp] theorem coeff_zero : (0 : Robba K).coeff = 0 := rfl
@[simp] theorem coeff_one : (1 : Robba K).coeff = Pi.single 0 1 := rfl
@[simp] theorem coeff_add (f g : Robba K) : (f + g).coeff = f.coeff + g.coeff := rfl
@[simp] theorem coeff_neg (f : Robba K) : (-f).coeff = -f.coeff := rfl
@[simp] theorem coeff_sub (f g : Robba K) : (f - g).coeff = f.coeff - g.coeff := rfl
@[simp] theorem coeff_smul (k : K) (f : Robba K) : (k • f).coeff = k • f.coeff := rfl
instance : AddCommGroup (Robba K) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
instance : CommRing (Robba K) :=
  { (inferInstance : AddCommGroup (Robba K)) with
    mul_assoc := fun f g h => by
      obtain ⟨ρ, hρ, hf, hg, hh⟩ := exists_common₃ f g h
      exact Robba.ext (cmul_assoc hρ hf hg hh)
    one_mul := fun f => Robba.ext (single_zero_one_cmul f.coeff)
    mul_one := fun f => Robba.ext (cmul_single_zero_one f.coeff)
    left_distrib := fun f g h => by
      obtain ⟨ρ, hρ, hf, hg, hh⟩ := exists_common₃ f g h
      exact Robba.ext (cmul_add hρ hf hg hh)
    right_distrib := fun f g h => by
      obtain ⟨ρ, hρ, hf, hg, hh⟩ := exists_common₃ f g h
      exact Robba.ext (add_cmul hρ hf hg hh)
    zero_mul := fun f => Robba.ext (zero_cmul f.coeff)
    mul_zero := fun f => Robba.ext (cmul_zero f.coeff)
    mul_comm := fun f g => Robba.ext (cmul_comm f.coeff g.coeff) }
def coeffHom : Robba K →+ (ℤ → K) where
  toFun := coeff
  map_zero' := rfl
  map_add' _ _ := rfl
instance : Module K (Robba K) :=
  Function.Injective.module K coeffHom coeff_injective fun _ _ => rfl
instance : Algebra K (Robba K) :=
  Algebra.ofModule (fun k f g => Robba.ext (smul_cmul k f.coeff g.coeff))
    (fun k f g => Robba.ext (cmul_smul k f.coeff g.coeff))
end Robba
namespace AnnulusRing
variable {r : ℝ} [Fact (r < 1)]
def toRobba : AnnulusRing.halfOpen K r →ₐ[K] Robba K where
  toFun f := ⟨f.coeff, ⟨r, Fact.out, fun ρ h1 h2 h3 => f.convergesAt ⟨h1, h2⟩ h3⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[simp] theorem coeff_toRobba (f : AnnulusRing.halfOpen K r) : (toRobba f).coeff = f.coeff := rfl
end AnnulusRing
namespace Robba
end Robba
namespace Laurent
end Laurent
namespace Robba
def bounded (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    Subring (Robba K) where
  carrier := {f | BddAbove (Set.range fun n => ‖f.coeff n‖)}
  mul_mem' {f g} hf hg := by
    obtain ⟨A, hA⟩ := hf
    obtain ⟨B, hB⟩ := hg
    refine ⟨max A 0 * max B 0, Set.forall_mem_range.2 fun n => ?_⟩
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun i => ?_
    rw [norm_mul]
    exact mul_le_mul ((hA ⟨i, rfl⟩).trans (le_max_left _ _))
      ((hB ⟨n - i, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  one_mem' := ⟨1, Set.forall_mem_range.2 fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · simp [Pi.single_apply, hn]⟩
  add_mem' {f g} hf hg := by
    obtain ⟨A, hA⟩ := hf
    obtain ⟨B, hB⟩ := hg
    exact ⟨A + B, Set.forall_mem_range.2 fun n =>
      (norm_add_le _ _).trans (add_le_add (hA ⟨n, rfl⟩) (hB ⟨n, rfl⟩))⟩
  zero_mem' := ⟨0, Set.forall_mem_range.2 fun n => by simp⟩
  neg_mem' {f} hf := by
    obtain ⟨A, hA⟩ := hf
    exact ⟨A, Set.forall_mem_range.2 fun n => by simpa using hA ⟨n, rfl⟩⟩
end Robba
namespace Laurent
end Laurent
namespace Robba
def single (k : ℤ) (c : K) : Robba K :=
  ⟨Pi.single k c, ⟨0, one_pos, fun ρ _ _ _ => convergesAt_single k c ρ⟩⟩
def T : Robba K := single 1 1
end Robba
end GroundTheory.PAdicHodge


