-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSOriginalIntegrand_comp_globalToOriginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:33.767141+00:00
-- url     : https://prove2.me/submissions/087b16ac-6693-465b-a1d7-611457112cba

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_73.hex_1a.Thm_Auto_aux_prismCoordinates_kernelArguments
public import Theorems.hex_0e.hex_2a.Thm_Auto_aux_prismPoint_eq_prismPullbackCoordinates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k)
    (phi : ℝ → ℝ) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_doublyCancellativeCSOriginalIntegrand n k hk hkn rho phi F ∘
      aux_doublyCancellativeCSGlobalToOriginal n k hkn =
    fun p : (((RealVector k × ℝ) × ℝ) × ℝ) × RealVector n =>
      aux_doublyCancellativeCSExpandedKernel k rho phi p.1 *
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i)
            (aux_prismPullback n k hkn h i p.1.1.1.1 p.1.1.1.2 p.2) := by
  funext p
  rcases p with ⟨⟨⟨⟨u, t⟩, r⟩, s⟩, z⟩
  let q := aux_prismCoordinates n k hkn (u, (t, z))
  have hargs := aux_prismCoordinates_kernelArguments n k hkn u t z
  have hu : q.1.2 - q.1.1 = u := congrArg Prod.fst hargs
  have ht : coordinateSum q.1.1 + coordinateSum q.2 = t := congrArg Prod.snd hargs
  have hprod :
      (∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i) (prismPoint hk hkn q.1 q.2 h i)) =
      ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i)
          (aux_prismPullback n k hkn h i u t z) := by
    apply Finset.prod_congr rfl
    intro h _
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (F (prismIndex hk hkn i))
      (aux_prismPoint_eq_prismPullbackCoordinates n k hk hkn u t z h i)
  change rho (q.1.2 - q.1.1, coordinateSum q.1.1 + coordinateSum q.2 - r - s) *
      phi r * phi s *
        (∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (prismPoint hk hkn q.1 q.2 h i)) = _
  rw [hu, ht, hprod]
  rfl
end Auto
