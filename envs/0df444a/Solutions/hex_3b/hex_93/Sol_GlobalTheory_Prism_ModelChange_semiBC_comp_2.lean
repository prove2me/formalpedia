-- Prove2me | solution 2 for GlobalTheory.Prism.ModelChange.semiBC_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:48:32.933947+00:00
-- url     : https://prove2.me/submissions/8ba6586f-dcd8-4684-bf04-23cb4a3747aa

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_03.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRealisationIndepAinfModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.Prism GlobalTheory.Prism.ModelChange
namespace GlobalTheory.Prism.ModelChange
theorem _root_.solution {A B C M N P : Type} [CommRing A] [CommRing B] [CommRing C]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [AddCommGroup P] [Module C P]
    {f : A →+* B} {g : B →+* C} {h : A →+* C} (hfg : ∀ a, g (f a) = h a)
    {u : M →ₛₗ[f] N} {v : N →ₛₗ[g] P} {w : M →ₛₗ[h] P} (hw : ∀ x, w x = v (u x))
    (hu : SemiBC u) (hv : SemiBC v) : SemiBC w := by
  intro Q _ _ q
  let q₁ : M →ₛₗ[f] Via g Q :=
    { toFun := fun x => (q x : Q)
      map_add' := fun x y => map_add q x y
      map_smul' := fun a x => by
        change q (a • x) = g (f a) • (q x : Q)
        rw [q.map_smulₛₗ, hfg] }
  obtain ⟨w₁, hw₁, hu₁⟩ := hu (Via g Q) q₁
  let w₂ : N →ₛₗ[g] Q :=
    { toFun := fun y => (w₁ y : Q)
      map_add' := fun y z => map_add w₁ y z
      map_smul' := fun b y => w₁.map_smul b y }
  obtain ⟨w₃, hw₃, hu₃⟩ := hv Q w₂
  refine ⟨w₃, fun x => ?_, fun w' hw' => ?_⟩
  · rw [hw, hw₃]; exact hw₁ x
  · let w'' : N →ₗ[B] Via g Q :=
      { toFun := fun y => (w' (v y) : Q)
        map_add' := fun y z => by
          change w' (v (y + z)) = w' (v y) + w' (v z)
          rw [map_add, map_add]
        map_smul' := fun b y => by
          change w' (v (b • y)) = g b • w' (v y)
          rw [v.map_smulₛₗ, w'.map_smul] }
    have h1 : w'' = w₁ := hu₁ w'' fun x => by
      change w' (v (u x)) = q x
      rw [← hw x]; exact hw' x
    exact hu₃ w' fun y => by
      change w' (v y) = (w₁ y : Q)
      rw [← h1]; rfl
end GlobalTheory.Prism.ModelChange
