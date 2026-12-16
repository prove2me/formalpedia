-- Prove2me | Definitions.hex_ef.hex_a4.Def_Chemotaxis_Paper3_StaticWAEvenReal
-- name    : Chemotaxis_Paper3_StaticWAEvenReal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:39.133167+00:00
-- url     : https://prove2.me/theorems/efa4ed42-53f3-5700-b068-a248237c5d55
-- title:
--   Real even and imaginary odd Wiener subspaces
-- statement:
--   For each $r\in\mathbb N$, the order-$r$ weighted Wiener space admits a continuous complex-linear inclusion into the unweighted Wiener space that leaves all coefficients unchanged. This inclusion and each coefficient evaluation have norm at most $1$, with coefficient evaluation regarded as real-linear. The real and imaginary parts of the coefficients and the parity defects $a_{-n}-a_n$ and $a_{-n}+a_n$ are continuous real-linear maps for every $n\in\mathbb Z$. The real even and imaginary odd subspaces are defined as intersections of the corresponding kernels. Their membership conditions are
--
--   $$
--   \begin{aligned}
--   a\in E_r &\Longleftrightarrow \bigl(\forall n\in\mathbb Z,\ \operatorname{Im}a_n=0\bigr)\land\bigl(\forall n\in\mathbb Z,\ a_{-n}=a_n\bigr),\\
--   a\in O_r &\Longleftrightarrow \bigl(\forall n\in\mathbb Z,\ \operatorname{Re}a_n=0\bigr)\land\bigl(\forall n\in\mathbb Z,\ a_{-n}=-a_n\bigr).
--   \end{aligned}
--   $$
--
--   The auxiliary facts give these coefficient characterizations and establish that both real subspaces are closed and complete in the inherited norm.
--
--   The subspaces provide complete coefficient spaces in which the required reality and parity conditions are imposed at every Fourier mode.
-- source:
--   Chemotaxis/Paper3/StaticWAEvenReal.lean, lines 27-236, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_57.hex_e7.Def_Chemotaxis_Wiener_WeightedL1Eval
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
/-- The identity-on-coefficients inclusion `WA r →ₗ[ℂ] WA 0`. -/
def inclZeroLM (r : ℕ) : WA r →ₗ[ℂ] WA 0 where
  toFun a := ⟨a.toFun, memW_mono (Nat.zero_le r) a.mem⟩
  map_add' a b := by
    apply WA.ext
    rfl
  map_smul' c a := by
    apply WA.ext
    rfl
/-- The continuous identity-on-coefficients inclusion `WA r →L[ℂ] WA 0`. -/
def inclZeroCLM (r : ℕ) : WA r →L[ℂ] WA 0 :=
  (inclZeroLM r).mkContinuous 1 (fun a => by
    change wNorm 0 a.toFun ≤ 1 * wNorm r a.toFun
    simpa using wNorm_mono_le (Nat.zero_le r) a.mem)
/-- Coefficient extraction regarded as a real linear map.  This is defined
directly because the historical `WA` scalar instances do not expose an
`IsScalarTower ℝ ℂ (WA r)` instance. -/
def coeffRLM (r : ℕ) (n : ℤ) : WA r →ₗ[ℝ] ℂ where
  toFun a := a.toFun n
  map_add' a b := rfl
  map_smul' c a := by
    change (((c : ℂ) • a).toFun n) = (c : ℂ) • a.toFun n
    rfl
/-- Coefficient extraction as a real continuous linear map. -/
def coeffRCLM (r : ℕ) (n : ℤ) : WA r →L[ℝ] ℂ :=
  (coeffRLM r n).mkContinuous 1 (fun a => by
    change ‖a.toFun n‖ ≤ 1 * ‖a‖
    rw [one_mul]
    calc
      ‖a.toFun n‖ = ‖(inclZeroCLM r a).toFun n‖ := rfl
      _ ≤ ‖inclZeroCLM r a‖ := WA.norm_coeff_le n (inclZeroCLM r a)
      _ ≤ ‖a‖ := by
        change wNorm 0 a.toFun ≤ wNorm r a.toFun
        exact wNorm_mono_le (Nat.zero_le r) a.mem)
@[simp]
theorem coeffRCLM_apply (r : ℕ) (n : ℤ) (a : WA r) :
    coeffRCLM r n a = a.toFun n :=
  rfl
/-- Imaginary part of the `n`th coefficient. -/
def imagCoeffCLM (r : ℕ) (n : ℤ) : WA r →L[ℝ] ℝ :=
  Complex.imCLM.comp (coeffRCLM r n)
/-- Real part of the `n`th coefficient. -/
def realCoeffCLM (r : ℕ) (n : ℤ) : WA r →L[ℝ] ℝ :=
  Complex.reCLM.comp (coeffRCLM r n)
/-- Defect from evenness at mode `n`. -/
def evenDefectCLM (r : ℕ) (n : ℤ) : WA r →L[ℝ] ℂ :=
  coeffRCLM r (-n) - coeffRCLM r n
@[simp]
theorem evenDefectCLM_apply (r : ℕ) (n : ℤ) (a : WA r) :
    evenDefectCLM r n a = a.toFun (-n) - a.toFun n := by
  simp [evenDefectCLM]
/-- Defect from oddness at mode `n`. -/
def oddDefectCLM (r : ℕ) (n : ℤ) : WA r →L[ℝ] ℂ :=
  coeffRCLM r (-n) + coeffRCLM r n
@[simp]
theorem oddDefectCLM_apply (r : ℕ) (n : ℤ) (a : WA r) :
    oddDefectCLM r n a = a.toFun (-n) + a.toFun n := by
  simp [oddDefectCLM]
/-- The real subspace of `WA r` with real, even Fourier coefficients. -/
def evenRealSubmodule (r : ℕ) : Submodule ℝ (WA r) :=
  (⨅ n : ℤ, (imagCoeffCLM r n).ker) ⊓
    (⨅ n : ℤ, (evenDefectCLM r n).ker)
/-- The real subspace of `WA r` with purely imaginary, odd Fourier coefficients. -/
def oddImagSubmodule (r : ℕ) : Submodule ℝ (WA r) :=
  (⨅ n : ℤ, (realCoeffCLM r n).ker) ⊓
    (⨅ n : ℤ, (oddDefectCLM r n).ker)
/-- Static real-even weighted Wiener coefficients. -/
abbrev EvenRealWA (r : ℕ) := evenRealSubmodule r
/-- Static imaginary-odd weighted Wiener coefficients. -/
abbrev OddImagWA (r : ℕ) := oddImagSubmodule r
theorem mem_evenRealSubmodule_iff (r : ℕ) (a : WA r) :
    a ∈ evenRealSubmodule r ↔
      (∀ n : ℤ, (a.toFun n).im = 0) ∧
      (∀ n : ℤ, a.toFun (-n) = a.toFun n) := by
  constructor
  · intro ha
    rw [evenRealSubmodule, Submodule.mem_inf] at ha
    constructor
    · intro n
      have hn := (Submodule.mem_iInf _).mp ha.1 n
      have hz := LinearMap.mem_ker.mp hn
      change imagCoeffCLM r n a = 0 at hz
      have hsimpa := hz
      exact hsimpa
    · intro n
      have hn := (Submodule.mem_iInf _).mp ha.2 n
      have hz := LinearMap.mem_ker.mp hn
      change evenDefectCLM r n a = 0 at hz
      exact sub_eq_zero.mp (by simpa using hz)
  · rintro ⟨him, heven⟩
    rw [evenRealSubmodule, Submodule.mem_inf]
    constructor
    · exact (Submodule.mem_iInf _).mpr fun n =>
        LinearMap.mem_ker.mpr (by
          change imagCoeffCLM r n a = 0
          have hsimpa := him n
          exact hsimpa)
    · exact (Submodule.mem_iInf _).mpr fun n =>
        LinearMap.mem_ker.mpr (by
          change evenDefectCLM r n a = 0
          simpa [sub_eq_zero] using heven n)
theorem mem_oddImagSubmodule_iff (r : ℕ) (a : WA r) :
    a ∈ oddImagSubmodule r ↔
      (∀ n : ℤ, (a.toFun n).re = 0) ∧
      (∀ n : ℤ, a.toFun (-n) = -a.toFun n) := by
  constructor
  · intro ha
    rw [oddImagSubmodule, Submodule.mem_inf] at ha
    constructor
    · intro n
      have hn := (Submodule.mem_iInf _).mp ha.1 n
      have hz := LinearMap.mem_ker.mp hn
      change realCoeffCLM r n a = 0 at hz
      have hsimpa := hz
      exact hsimpa
    · intro n
      have hn := (Submodule.mem_iInf _).mp ha.2 n
      have hz := LinearMap.mem_ker.mp hn
      change oddDefectCLM r n a = 0 at hz
      exact add_eq_zero_iff_eq_neg.mp (by simpa using hz)
  · rintro ⟨hre, hodd⟩
    rw [oddImagSubmodule, Submodule.mem_inf]
    constructor
    · exact (Submodule.mem_iInf _).mpr fun n =>
        LinearMap.mem_ker.mpr (by
          change realCoeffCLM r n a = 0
          have hsimpa := hre n
          exact hsimpa)
    · exact (Submodule.mem_iInf _).mpr fun n =>
        LinearMap.mem_ker.mpr (by
          change oddDefectCLM r n a = 0
          simpa [add_eq_zero_iff_eq_neg] using hodd n)
theorem isClosed_evenRealSubmodule (r : ℕ) :
    IsClosed (evenRealSubmodule r : Set (WA r)) := by
  have hset :
      (evenRealSubmodule r : Set (WA r)) =
        (⋂ n : ℤ, ((imagCoeffCLM r n).ker : Set (WA r))) ∩
          (⋂ n : ℤ, ((evenDefectCLM r n).ker : Set (WA r))) := by
    ext a
    simp [evenRealSubmodule]
  rw [hset]
  exact (isClosed_iInter fun n => (imagCoeffCLM r n).isClosed_ker).inter
    (isClosed_iInter fun n => (evenDefectCLM r n).isClosed_ker)
theorem isClosed_oddImagSubmodule (r : ℕ) :
    IsClosed (oddImagSubmodule r : Set (WA r)) := by
  have hset :
      (oddImagSubmodule r : Set (WA r)) =
        (⋂ n : ℤ, ((realCoeffCLM r n).ker : Set (WA r))) ∩
          (⋂ n : ℤ, ((oddDefectCLM r n).ker : Set (WA r))) := by
    ext a
    simp [oddImagSubmodule]
  rw [hset]
  exact (isClosed_iInter fun n => (realCoeffCLM r n).isClosed_ker).inter
    (isClosed_iInter fun n => (oddDefectCLM r n).isClosed_ker)
noncomputable instance evenRealWACompleteSpace (r : ℕ) :
    CompleteSpace (EvenRealWA r) :=
  (isClosed_evenRealSubmodule r).completeSpace_coe
noncomputable instance oddImagWACompleteSpace (r : ℕ) :
    CompleteSpace (OddImagWA r) :=
  (isClosed_oddImagSubmodule r).completeSpace_coe
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
namespace EvenRealWA
theorem coeff_im_eq_zero {r : ℕ} (a : EvenRealWA r) (n : ℤ) :
    (a.1.toFun n).im = 0 :=
  (mem_evenRealSubmodule_iff r a.1).mp a.2 |>.1 n
theorem coeff_neg {r : ℕ} (a : EvenRealWA r) (n : ℤ) :
    a.1.toFun (-n) = a.1.toFun n :=
  (mem_evenRealSubmodule_iff r a.1).mp a.2 |>.2 n
end EvenRealWA
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
namespace OddImagWA
theorem coeff_re_eq_zero {r : ℕ} (a : OddImagWA r) (n : ℤ) :
    (a.1.toFun n).re = 0 :=
  (mem_oddImagSubmodule_iff r a.1).mp a.2 |>.1 n
theorem coeff_neg {r : ℕ} (a : OddImagWA r) (n : ℤ) :
    a.1.toFun (-n) = -a.1.toFun n :=
  (mem_oddImagSubmodule_iff r a.1).mp a.2 |>.2 n
end OddImagWA
end Chemotaxis.M3Counterexample
end
end


