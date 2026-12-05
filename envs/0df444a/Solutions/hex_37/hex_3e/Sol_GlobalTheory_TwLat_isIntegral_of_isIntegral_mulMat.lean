-- Prove2me | solution 1 for GlobalTheory.TwLat.isIntegral_of_isIntegral_mulMat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:25:00.983919+00:00
-- url     : https://prove2.me/submissions/3f452a94-fc9c-457f-995a-8a8ef60be2c0

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMatInjective
import Definitions.hex_c7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsCompactClosureZpowers
import Definitions.hex_ae.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsOfIsCompactClosureZpowersMul
import Theorems.hex_5e.hex_81.Thm_GlobalTheory_TwLat_mulMatHom_algebraMap
import Theorems.hex_48.hex_11.Thm_GlobalTheory_TwLat_mulMatHom_apply
import Theorems.hex_91.hex_72.Thm_GlobalTheory_TwLat_mulMatHom_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.TwLat
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {K : GlobalTheory.UnitLemma.UQ}
  (e : K.E ≃+* w.adicCompletion E) {B : GlobalTheory.UnitLemma.InvAlg K} {m : ℕ} (b : Module.Basis (Fin m) K.E B.A)
theorem solution
    (hint : ∀ x, x ∈ (algebraMap K.O K.E).range ↔ Valued.v (e x) ≤ 1) (a : B.A)
    (h : IsIntegral (w.adicCompletionIntegers E) (mulMat e b a)) : IsIntegral K.O a := by
  obtain ⟨p, hpm, hp⟩ := h
  set Q : (w.adicCompletion E)[X] := p.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) with hQdef
  have hQ : aeval (mulMat e b a) Q = 0 := by
    rw [hQdef, aeval_map_algebraMap]; exact hp
  set Q' : K.E[X] := Q.map e.symm.toRingHom with hQ'def
  have hQQ : Q'.map (e : K.E →+* w.adicCompletion E) = Q := by
    rw [hQ'def, Polynomial.map_map]
    convert Polynomial.map_id
    ext x; simp
  have hu : aeval a Q' = 0 := by
    apply mulMatHom_injective e b
    rw [map_zero, aeval_def, Polynomial.hom_eval₂]
    have hc : (mulMatHom e b).comp (algebraMap K.E B.A) =
        (algebraMap (w.adicCompletion E) (Matrix (Fin m) (Fin m) (w.adicCompletion E))).comp
          (e : K.E →+* w.adicCompletion E) := by
      ext x; simp [mulMatHom_algebraMap]
    rw [hc, ← Polynomial.eval₂_map, hQQ, mulMatHom_apply, ← aeval_def]
    exact hQ
  have hlift : Q' ∈ Polynomial.lifts (algebraMap K.O K.E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [hQ'def, Polynomial.coeff_map, hQdef, Polynomial.coeff_map]
    have hv : Valued.v (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E) (p.coeff i)) ≤ 1 :=
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (p.coeff i).2
    have := (hint (e.symm (algebraMap _ _ (p.coeff i)))).2 (by simpa using hv)
    simpa using this
  obtain ⟨P, hPm, -, hPmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (by rw [hQ'def]; exact (hpm.map _).map _)
  refine ⟨P, hPmon, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap K.E, hPm]
  exact hu
