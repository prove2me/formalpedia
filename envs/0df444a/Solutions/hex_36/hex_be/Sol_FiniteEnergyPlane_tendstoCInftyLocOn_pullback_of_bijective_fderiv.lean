-- Prove2me | solution 1 for FiniteEnergyPlane.tendstoCInftyLocOn_pullback_of_bijective_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T06:29:09.019089+00:00
-- url     : https://prove2.me/submissions/e1dd04c5-849d-4647-ab4a-19813419f997

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Theorems.hex_91.hex_fa.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem aprp_tendsto_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (O : Set X) :
    JHolomorphic.TendstoCInftyLocOn (fun _ => f) f O := by
  intro K _ _ m
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  exact Eventually.of_forall fun _ _ _ => by simpa using he

theorem aprp_tendsto_prodMk {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a : X → Y) (f : ℕ → X → Z) (g : X → Z) (O : Set X) (hO : IsOpen O)
    (ha : ContDiffOn ℝ ∞ a O) (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) O) (hg : ContDiffOn ℝ ∞ g O)
    (h : JHolomorphic.TendstoCInftyLocOn f g O) :
    JHolomorphic.TendstoCInftyLocOn (fun ν x => (a x, f ν x)) (fun x => (a x, g x)) O := by
  intro K hK hc m
  have hT := h K hK hc m
  rw [Metric.tendstoUniformlyOn_iff] at hT ⊢
  intro e he
  filter_upwards [hT e he] with ν hν x hx
  have hxO := hO.mem_nhds (hK hx)
  have hm : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have h1 := iteratedFDeriv_prodMk ((ha.contDiffAt hxO).of_le hm)
    (((hf ν).contDiffAt hxO).of_le hm) le_rfl
  have h2 := iteratedFDeriv_prodMk ((ha.contDiffAt hxO).of_le hm)
    ((hg.contDiffAt hxO).of_le hm) le_rfl
  rw [h1, h2]
  refine lt_of_le_of_lt ?_ (hν x hx)
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun w => ?_
  have : ((iteratedFDeriv ℝ m a x).prod (iteratedFDeriv ℝ m g x) -
      (iteratedFDeriv ℝ m a x).prod (iteratedFDeriv ℝ m (f ν) x)) w =
      ((0 : Y), (iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m (f ν) x) w) := by
    simp [ContinuousMultilinearMap.sub_apply]
  rw [this, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact ContinuousMultilinearMap.le_opNorm _ _

theorem tendstoCInftyLocOn_pullback_of_bijective_fderiv_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (W : Set E)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hJν : ∀ ν, ContDiffOn ℝ ∞ (Jν ν) W)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J W) (f : F → E) (O : Set F) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hfW : Set.MapsTo f O W)
    (hbij : ∀ p ∈ O, Function.Bijective (fderiv ℝ f p)) :
    JHolomorphic.TendstoCInftyLocOn
      (fun ν p => (fderiv ℝ f p).inverse.comp ((Jν ν (f p)).comp (fderiv ℝ f p)))
      (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) O := by
  have hcomp : JHolomorphic.TendstoCInftyLocOn (fun ν => Jν ν ∘ f) (J ∘ f) O :=
    tendstoCInftyLocOn_comp hO hW (fun _ => f) f Jν J (fun _ => hf) hf hJν hJ (fun _ => hfW) hfW
      (aprp_tendsto_const f O) hconv
  have hpair := aprp_tendsto_prodMk (fun p : F => p) (fun ν => Jν ν ∘ f) (J ∘ f) O hO
    contDiffOn_id (fun ν => (hJν ν).comp hf hfW) (hJ.comp hf hfW) hcomp
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by simp)
  have hinv : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ f p).inverse) O := by
    intro p hp
    have hAe := hbij p hp
    let A : F ≃L[ℝ] E :=
      (LinearEquiv.ofBijective (fderiv ℝ f p : F →ₗ[ℝ] E) hAe).toContinuousLinearEquiv
    have hA : fderiv ℝ f p = (A : F →L[ℝ] E) := by ext x; rfl
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ f p) := by
      rw [hA]; exact contDiffAt_map_inverse A
    exact (h1.comp p (hdf.contDiffAt (hO.mem_nhds hp))).contDiffWithinAt
  set Θ : F × (E →L[ℝ] E) → F →L[ℝ] F := fun q =>
    (fderiv ℝ f q.1).inverse.comp (q.2.comp (fderiv ℝ f q.1)) with hΘ
  have hΘs : ContDiffOn ℝ ∞ Θ (O ×ˢ univ) := by
    have e1 : MapsTo (Prod.fst : F × (E →L[ℝ] E) → F) (O ×ˢ univ) O := fun q hq => hq.1
    exact (hinv.comp contDiffOn_fst e1).clm_comp
      (contDiffOn_snd.clm_comp (hdf.comp contDiffOn_fst e1))
  exact tendstoCInftyLocOn_comp hO (hO.prod isOpen_univ)
    (fun ν p => (p, (Jν ν ∘ f) p)) (fun p => (p, (J ∘ f) p)) (fun _ => Θ) Θ
    (fun ν => contDiffOn_id.prodMk ((hJν ν).comp hf hfW)) (contDiffOn_id.prodMk (hJ.comp hf hfW))
    (fun _ => hΘs) hΘs (fun ν p hp => ⟨hp, trivial⟩) (fun p hp => ⟨hp, trivial⟩) hpair
    (aprp_tendsto_const Θ _)

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (W : Set E)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hJν : ∀ ν, ContDiffOn ℝ ∞ (Jν ν) W)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J W) (f : F → E) (O : Set F) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hfW : Set.MapsTo f O W)
    (hbij : ∀ p ∈ O, Function.Bijective (fderiv ℝ f p)) :
    JHolomorphic.TendstoCInftyLocOn
      (fun ν p => (fderiv ℝ f p).inverse.comp ((Jν ν (f p)).comp (fderiv ℝ f p)))
      (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) O :=
  tendstoCInftyLocOn_pullback_of_bijective_fderiv_aux J Jν W hW hJ hJν hconv f O hO hf hfW hbij
