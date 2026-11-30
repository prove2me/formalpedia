-- Prove2me | solution 1 for UpperTheory.V.Pa.Det.detFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:32:54.89982+00:00
-- url     : https://prove2.me/submissions/dd8fb308-fc00-49dd-8c06-2eab1ee4c21c

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_00.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_PhiSub
import Definitions.hex_73.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_AcConst
import Definitions.hex_aa.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_SubMulAddEpM
import Definitions.hex_b5.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FinSub
import Definitions.hex_4e.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DetFin
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_13.hex_7d.Thm_UpperTheory_V_Pa_Det_finSub
import Theorems.hex_2a.hex_7d.Thm_UpperTheory_V_Pa_Det_matFg
import Theorems.hex_72.hex_8e.Thm_UpperTheory_V_Pa_Det_phiSub
import Theorems.hex_a1.hex_d7.Thm_UpperTheory_V_Pa_Det_rho1Hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
private theorem ac_mul {G R : Type} [TopologicalSpace G] [CommRing R] {I : Ideal R} {f h : G → R}
    (hf : AdicCont I f) (hh : AdicCont I h) : AdicCont I fun g => f g * h g := by
  intro N
  simpa only [map_mul] using (hf N).comp₂ (hh N) (· * ·)
private theorem ac_add {G R : Type} [TopologicalSpace G] [CommRing R] {I : Ideal R} {f h : G → R}
    (hf : AdicCont I f) (hh : AdicCont I h) : AdicCont I fun g => f g + h g := by
  intro N
  simpa only [map_add] using (hf N).comp₂ (hh N) (· + ·)
private theorem ac_const {G R : Type} [TopologicalSpace G] [CommRing R] {I : Ideal R} (c : R) :
    AdicCont I fun _ : G => c := fun _ => IsLocallyConstant.const _
private theorem ac_sum {G R ι : Type} [TopologicalSpace G] [CommRing R] {I : Ideal R} (s : Finset ι)
    {f : ι → G → R} (hf : ∀ i, AdicCont I (f i)) : AdicCont I fun g => ∑ i ∈ s, f i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ac_const (G := G) (I := I) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ac_add (hf a) ih
private theorem ac_map {G A R : Type} [TopologicalSpace G] [CommRing A] [CommRing R] (φ : A →+* R) (t : A)
    {f : G → A} (hf : AdicCont (Ideal.span {t}) f) : AdicCont (Ideal.span {φ t}) fun g => φ (f g) := by
  intro N
  have hle : (Ideal.span {t}) ^ N ≤ ((Ideal.span {φ t}) ^ N).comap φ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  have h := (hf N).comp (Ideal.quotientMap ((Ideal.span {φ t}) ^ N) φ hle)
  simpa [Function.comp_def, Ideal.quotientMap_mk] using h
private theorem dd_sum {X ι Y : Type} [CommRing X] [AddCommMonoid Y] {g : ℕ} (p : DD X g → Y) (h0 : p 0 = 0)
    (ha : ∀ x y, p (x + y) = p x + p y) (s : Finset ι) (f : ι → DD X g) : p (∑ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using h0
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ha, ih]
private theorem epM_entry {X : Type} [CommRing X] {g n : ℕ} (Z : Fin g → Matrix (Fin n) (Fin n) X) (a b : Fin n) :
    DD.epM Z a b = ∑ j, DD.C (Z j a b) * (⟨0, Pi.single j 1, 0, 0⟩ : DD X g) := by
  have hm : ∀ j, DD.C (Z j a b) * (⟨0, Pi.single j 1, 0, 0⟩ : DD X g)
      = (⟨0, Pi.single j (Z j a b), 0, 0⟩ : DD X g) := by
    intro j
    apply DD.ext
    · show Z j a b * 0 = 0
      simp
    · funext i
      show Z j a b * (Pi.single j (1 : X) : Fin g → X) i + (0 : Fin g → X) i * 0
        = (Pi.single j (Z j a b) : Fin g → X) i
      by_cases h : i = j
      · subst h
        simp
      · simp [Pi.single_apply, h]
    · funext i
      show Z j a b * (0 : Fin g → X) i + (0 : Fin g → X) i * 0 = (0 : Fin g → X) i
      simp
    · show Z j a b * 0 + 0 * 0 + ∑ k, ((0 : Fin g → X) k * (0 : Fin g → X) k
          + (0 : Fin g → X) k * (Pi.single j (1 : X) : Fin g → X) k) = 0
      simp
  simp_rw [hm]
  ext i
  · rw [dd_sum (fun x : DD X g => x.a) rfl (fun _ _ => rfl)]
    simp [DD.epM]
  · rw [dd_sum (fun x : DD X g => x.ep i) rfl (fun _ _ => rfl)]
    simp [DD.epM, Pi.single_apply]
  · rw [dd_sum (fun x : DD X g => x.ep' i) rfl (fun _ _ => rfl)]
    simp [DD.epM]
  · rw [dd_sum (fun x : DD X g => x.eta) rfl (fun _ _ => rfl)]
    simp [DD.epM]
private theorem charK (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [Finite K] [Algebra ℤ_[l] K] : CharP K l := by
  have hl : (algebraMap ℤ_[l] K) (l : ℤ_[l]) = 0 := by
    by_contra hne
    have hinj : Function.Injective (algebraMap ℤ_[l] K) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      by_contra ha0
      have hker : RingHom.ker (algebraMap ℤ_[l] K) ≠ ⊥ := by
        intro h
        apply ha0
        have hmem : a ∈ RingHom.ker (algebraMap ℤ_[l] K) := ha
        rw [h] at hmem
        exact hmem
      obtain ⟨m, hm⟩ := PadicInt.ideal_eq_span_pow_p hker
      have hmem : (l : ℤ_[l]) ^ m ∈ RingHom.ker (algebraMap ℤ_[l] K) := by
        rw [hm]
        exact Ideal.subset_span rfl
      rw [RingHom.mem_ker, map_pow] at hmem
      exact hne (pow_eq_zero_iff'.mp hmem).1
    have : Finite ℤ_[l] := Finite.of_injective _ hinj
    have : Finite ℤ := Finite.of_injective (Int.cast : ℤ → ℤ_[l]) Int.cast_injective
    exact not_finite ℤ
  have hK : ((l : ℕ) : K) = 0 := by
    rw [← map_natCast (algebraMap ℤ_[l] K)]
    exact hl
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).mpr hK
private theorem lc_zp {l : ℕ} [Fact l.Prime] {G R : Type} [TopologicalSpace G] [CommRing R] (φ : ℤ_[l] →+* R)
    (hl : (l : R) = 0) {e : G → ℤ_[l]} (he : Continuous e) : IsLocallyConstant fun g => φ (e g) := by
  have hφ : IsLocallyConstant (φ : ℤ_[l] → R) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    rw [Metric.mem_ball, dist_eq_norm, PadicInt.norm_lt_one_iff_dvd] at hy
    obtain ⟨c, hc⟩ := hy
    have hy' : y = x + (l : ℤ_[l]) * c := by rw [← hc]; ring
    rw [hy', map_add, map_mul, map_natCast, hl, zero_mul, add_zero]
  exact hφ.comp_continuous he
end

set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa.Det
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} {x : NP F n} (k : Kap x) (S : Set F.G₀), PhiCond F.Γ l → Detects k S → ∃ T : Finset F.G₀, (T : Set F.G₀) ⊆ S ∧ Detects k (T : Set F.G₀) := by
  intro l _ F n x k S hΦ hdet
  classical
  haveI : CharP x.K l := charK l x.K
  haveI : Module.Free x.A (DD x.A k.g) := Module.Free.of_equiv (ddLin x.A k.g).symm
  haveI : Module.Finite x.A (DD x.A k.g) := Module.Finite.equiv (ddLin x.A k.g).symm
  haveI : CompactSpace F.G₀ :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ F.η_open).isCompact
  let I : Ideal (DD x.A k.g) := Ideal.span {algebraMap x.A (DD x.A k.g) x.t}
  let χ : F.G₀ →* DD x.A k.g :=
    (algebraMap x.A (DD x.A k.g)).toMonoidHom.comp ((algebraMap ℤ_[l] x.A).toMonoidHom.comp
      ((Units.coeHom ℤ_[l]).comp (F.ε.comp F.η.ker.subtype)))
  let r : F.G₀ →* Matrix (Fin n) (Fin n) (DD x.A k.g) :=
    ⟨⟨k.ρ1 x.A, (Det.rho1Hom k x.A).1⟩, (Det.rho1Hom k x.A).2.1⟩
  let Zb : Submodule x.A (F.G₀ → Matrix (Fin n) (Fin n) (DD x.A k.g)) :=
    { carrier := {z | (∀ i j, AdicCont I fun g => z g i j) ∧ TwCoc (⇑χ) (⇑r) Set.univ z}
      zero_mem' := by
        refine ⟨fun _ _ => ac_const 0, fun g _ h _ => ?_⟩
        simp
      add_mem' := by
        intro a b ha hb
        refine ⟨fun i j => ac_add (ha.1 i j) (hb.1 i j), fun g _ h _ => ?_⟩
        simp only [Pi.add_apply]
        rw [ha.2 g trivial h trivial, hb.2 g trivial h trivial]
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
        abel
      smul_mem' := by
        intro c z hz
        refine ⟨fun i j => ?_, fun g _ h _ => ?_⟩
        · have h := ac_mul (ac_const (G := F.G₀) (I := I) (algebraMap x.A (DD x.A k.g) c)) (hz.1 i j)
          simpa [Algebra.smul_def] using h
        · simp only [Pi.smul_apply]
          rw [hz.2 g trivial h trivial, smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_comm c (χ g)] }
  have hG : PhiCond F.G₀ l := Det.phiSub l F.η.ker F.η_open hΦ
  have he : Continuous fun g : F.G₀ => ((F.ε g : ℤ_[l]ˣ) : ℤ_[l]) :=
    Units.continuous_val.comp (F.ε_cont.comp continuous_subtype_val)
  have hA : AdicCont (Ideal.span {x.t}) fun g : F.G₀ => algebraMap ℤ_[l] x.A (F.ε g) := by
    intro N
    have hl : ((l : ℕ) : x.A ⧸ (Ideal.span {x.t}) ^ N) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_natCast (algebraMap x.K x.A),
        CharP.cast_eq_zero, map_zero, map_zero]
    exact lc_zp ((Ideal.Quotient.mk _).comp (algebraMap ℤ_[l] x.A)) hl he
  have hχ : AdicCont I χ := ac_map (algebraMap x.A (DD x.A k.g)) x.t hA
  have hE : ∀ a b, AdicCont I fun g => DD.epM (fun j => (k.κ j g).map (algebraMap x.A x.A)) a b := by
    intro a b
    simp_rw [epM_entry]
    refine ac_sum _ (fun j => ac_mul ?_ (ac_const _))
    exact ac_map (algebraMap x.A (DD x.A k.g)) x.t ((k.mem j).2.1 a b)
  have hρ : ∀ a b, AdicCont I fun g => x.ρX (DD x.A k.g) g a b := by
    intro a b
    have h := x.cont a b
    rw [PowerSeries.maximalIdeal_eq_span_X] at h
    exact ac_map (algebraMap x.A (DD x.A k.g)) PowerSeries.X h
  have hr : ∀ i j, AdicCont I fun g => r g i j := by
    intro i j
    show AdicCont I fun g => ((1 + DD.epM fun j => (k.κ j g).map (algebraMap x.A x.A))
      * x.ρX (DD x.A k.g) g) i j
    simp only [Matrix.mul_apply, Matrix.add_apply]
    exact ac_sum _ fun m => ac_mul (ac_add (ac_const _) (hE i m)) (hρ m j)
  have hFG : Zb.FG := Det.matFg l χ r Zb hG hχ hr (fun z hz => hz)
  let etaL : DD x.A k.g →ₗ[x.A] x.A :=
    (LinearMap.snd x.A _ _).comp ((LinearMap.snd x.A _ _).comp
      ((LinearMap.snd x.A _ _).comp (ddLin x.A k.g).toLinearMap))
  let f : S → (F.G₀ → Matrix (Fin n) (Fin n) (DD x.A k.g)) →ₗ[x.A] x.A := fun σ =>
    etaL.comp ((Matrix.traceLinearMap (Fin n) x.A (DD x.A k.g)).comp
      ((LinearMap.mulRight x.A (k.ρ1 x.A σ)).comp (LinearMap.proj (σ : F.G₀))))
  let B : Submodule x.A (F.G₀ → Matrix (Fin n) (Fin n) (DD x.A k.g)) := ⨅ σ : S, LinearMap.ker (f σ)
  obtain ⟨T, hT⟩ := Det.finSub x.t Zb B f PowerSeries.X_irreducible hFG
    (fun i b hb => LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hb i))
    (fun z _ hz => ⟨0, by
      rw [pow_zero, one_smul]
      exact (Submodule.mem_iInf _).mpr fun i => LinearMap.mem_ker.mpr (hz i)⟩)
  refine ⟨T.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro σ hσ
    rw [Finset.coe_map, Set.mem_image] at hσ
    obtain ⟨i, _, rfl⟩ := hσ
    exact i.2
  · intro z hz hvan
    have hzZ : z ∈ Zb := ⟨hz.2.1, fun g _ h _ => hz.2.2.1 g h⟩
    obtain ⟨s, hs⟩ := hT z hzZ (fun i hi => hvan _ (Finset.mem_map_of_mem _ hi))
    apply hdet z hz
    intro σ hσ
    have h1 : f ⟨σ, hσ⟩ (x.t ^ s • z) = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hs ⟨σ, hσ⟩)
    rw [map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
end UpperTheory.V.Pa.Det
