-- Prove2me | solution 1 for Auto.positivityM_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:09:38.488875+00:00
-- url     : https://prove2.me/submissions/0862270c-3695-47b5-9297-cdcf21114efd

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0
public import Theorems.hex_d4.hex_a9.Thm_Auto_positivityM_memW0
public import Theorems.hex_39.hex_3c.Thm_Auto_aux_mToK_tensorSquareExtension_eq_positivity_nonlast
public import Theorems.hex_85.hex_f8.Thm_Auto_aux_mToK_nonnegative
public import Theorems.hex_92.hex_7c.Thm_Auto_aux_mToK_tensorSquareExtension_eq_positivity_last
public import Theorems.hex_20.hex_27.Thm_Auto_aux_prism_one_rankOne_nonnegative
public import Theorems.hex_73.hex_25.Thm_Auto_aux_mToK_tensorSquareExtension_one_eq
public import Theorems.hex_bf.hex_86.Thm_Auto_positivityKernel_nonnegative


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin k) (tildeM : MKernel (k - 1)) (htildeM : MemW0 tildeM)
    (htildeM_nonneg : ∀ y, 0 ≤ tildeM y) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    0 ≤ prismForm n k hk hkn (tensorSquareExtension k hk i tildeM phi) (fun a z => F a z) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      have hi : i = (0 : Fin 1) := Fin.eq_zero i
      subst i
      have hM : MemW0 (tensorSquareExtension 1 hk 0 tildeM phi) :=
        positivityM_memW0 n 1 hk hkn 0 tildeM htildeM htildeM_nonneg phi hphi
      let K : KKernel 1 := mToK 1 hk (tensorSquareExtension 1 hk 0 tildeM phi)
      have hKmem : MemW0 K := by
        exact mToK_memW0 n 1 hk hkn (tensorSquareExtension 1 hk 0 tildeM phi) hM
      have hK : ∀ u : RealVector 1 × ℝ,
          K u = tildeM default * phi (u.1 0 + u.2) * phi u.2 := by
        intro u
        simpa [K] using aux_mToK_tensorSquareExtension_one_eq tildeM phi u
      have hc : 0 ≤ tildeM default := htildeM_nonneg default
      change 0 ≤ prismBrascampLiebForm n 1 hk hkn K (fun a z => F a z)
      exact aux_prism_one_rankOne_nonnegative n (by omega) (tildeM default) hc phi F K hKmem hK
    | succ d =>
      have hrho : MemW0 (mToK (d + 1) (by omega) tildeM) :=
        mToK_memW0 n (d + 1) (by omega) (by omega) tildeM htildeM
      have hrho_nonneg : ∀ u, 0 ≤ mToK (d + 1) (by omega) tildeM u := by
        intro u
        exact aux_mToK_nonnegative (d + 1) (by omega) tildeM htildeM_nonneg u
      by_cases hi : i = Fin.last (d + 1)
      · subst i
        unfold prismForm
        rw [aux_mToK_tensorSquareExtension_eq_positivity_last d tildeM htildeM phi hphi]
        exact positivityKernel_nonnegative n (d + 1) (by omega) (by omega)
          (mToK (d + 1) (by omega) tildeM) hrho hrho_nonneg phi hphi (Fin.last (d + 1)) F hF
      · unfold prismForm
        rw [aux_mToK_tensorSquareExtension_eq_positivity_nonlast d i hi tildeM htildeM phi hphi]
        exact positivityKernel_nonnegative n (d + 1) (by omega) (by omega)
          (mToK (d + 1) (by omega) tildeM) hrho hrho_nonneg phi hphi i F hF
end Auto
