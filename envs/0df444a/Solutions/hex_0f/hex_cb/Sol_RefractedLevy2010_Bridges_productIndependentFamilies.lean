-- Prove2me | solution 1 for RefractedLevy2010.Bridges.productIndependentFamilies
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:18:53.111039+00:00
-- url     : https://prove2.me/submissions/eccfaaa3-cb3f-4272-939f-b0cb8a1bc7b4

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
noncomputable section

theorem solution {Ω Ω' I E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace F] [Fintype I]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : I → Ω → E) (Y : I → Ω' → F)
    (hmX : ∀ i, Measurable (X i)) (hmY : ∀ i, Measurable (Y i))
    (hX : iIndepFun X P) (hY : iIndepFun Y Q) :
    iIndepFun (fun i (ω : Ω × Ω') => (X i ω.1,Y i ω.2)) (P.prod Q) := by
  classical
  let H (i : I) := (P.map (X i)).prod (Q.map (Y i))
  let Z (ω : Ω × Ω') (i : I) := (X i ω.1,Y i ω.2)
  have hz (i : I) : Measurable (fun ω => Z ω i) :=
    ((hmX i).comp measurable_fst).prodMk ((hmY i).comp measurable_snd)
  haveI (i : I) : IsProbabilityMeasure (P.map (X i)) :=
    Measure.isProbabilityMeasure_map (hmX i).aemeasurable
  haveI (i : I) : IsProbabilityMeasure (Q.map (Y i)) :=
    Measure.isProbabilityMeasure_map (hmY i).aemeasurable
  haveI (i : I) : IsProbabilityMeasure (H i) := by dsimp [H]; infer_instance
  have mH (i : I) : (P.prod Q).map (fun ω => Z ω i)=H i :=
    (Measure.map_prod_map P Q (hmX i) (hmY i)).symm
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hz i).aemeasurable)).mpr
  change (P.prod Q).map Z = Measure.pi (fun i => (P.prod Q).map (fun ω => Z ω i))
  simp_rw [mH]
  let U (ω : Ω) (i : I) := X i ω
  let V (ω : Ω') (i : I) := Y i ω
  let regroup (p : (I → E) × (I → F)) (i : I) := (p.1 i,p.2 i)
  have hU : Measurable U := measurable_pi_lambda _ hmX
  have hV : Measurable V := measurable_pi_lambda _ hmY
  have hm : Measurable regroup := by fun_prop
  have hUmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmX i).aemeasurable)).mp hX
  have hVmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmY i).aemeasurable)).mp hY
  have hc : Z = regroup ∘ Prod.map U V := rfl
  rw [hc,← Measure.map_map hm (hU.prodMap hV),← Measure.map_prod_map P Q hU hV]
  change ((P.map fun ω i => X i ω).prod (Q.map fun ω i => Y i ω)).map regroup = _
  rw [hUmap,hVmap]
  let C (i : I) : Set (Set (E × F)) :=
    Set.image2 (· ×ˢ ·) {s : Set E | MeasurableSet s} {s : Set F | MeasurableSet s}
  refine (Measure.pi_eq_generateFrom (μ := H) (C := C) (fun _ => ?_)
    (fun _ => ?_) (fun _ => ?_) ?_).symm
  · exact generateFrom_prod
  · exact isPiSystem_prod
  · refine ⟨fun _ => univ,fun _ => ⟨univ,MeasurableSet.univ,univ,MeasurableSet.univ,Set.univ_prod_univ⟩,
      fun _ => measure_lt_top _ _,?_⟩
    ext x
    simp
  · intro s hs
    choose A hA B hB hS using hs
    have hS' (i : I) : s i = A i ×ˢ B i := (hS i).symm
    have E₀ : regroup ⁻¹' univ.pi s = univ.pi A ×ˢ univ.pi B := by
      ext p
      simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_prod,regroup,hS',forall_and]
    rw [Measure.map_apply hm (.univ_pi fun i => (hS' i).symm ▸ (hA i).prod (hB i)),E₀,
      Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
    simp only [hS',H,Measure.prod_prod]
