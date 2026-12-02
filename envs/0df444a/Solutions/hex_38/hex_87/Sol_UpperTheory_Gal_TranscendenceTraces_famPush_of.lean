-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.famPush_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:37:47.761156+00:00
-- url     : https://prove2.me/submissions/3335cd33-9fee-4f5f-b41a-35b7fc37d22f

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_f9.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PFamPush
import Theorems.hex_2b.hex_9e.Thm_UpperTheory_Gal_TranscendenceTraces_Sq_finite
import Theorems.hex_2f.hex_b2.Thm_UpperTheory_Gal_TranscendenceTraces_fib_bijOn
import Theorems.hex_9d.hex_ac.Thm_UpperTheory_Gal_TranscendenceTraces_map_res
import Theorems.hex_43.hex_d9.Thm_UpperTheory_Gal_TranscendenceTraces_res_id
import Theorems.hex_ec.hex_70.Thm_UpperTheory_Gal_TranscendenceTraces_res_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
private theorem sum_push (hS : SumComp) (hF : FibFin) {q : ℕ} {i : ℤ} {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') (p : Z' ⟶ S)
    [IsFinite h] [IsFinite p] (w : Wt Z) (A : Sq p) (a : Sec (tw q i) A.V) (b : Sec (tw q i) A.U)
    (hb : IsSum w (sqPush h p A) (Sec.res (pullback.snd h A.v) a) b) : IsSum (w.push h) A a b := by
  intro Ω _ _ x
  haveI := A.finite
  refine (hb Ω x).trans ((hS (pullback.snd h A.v) A.r Ω x _
    (fun z => w Ω (z ≫ pullback.fst h A.v) • Sec.res z (Sec.res (pullback.snd h A.v) a))).trans ?_)
  refine finsum_congr fun y => finsum_congr fun hy => ?_
  have hfin := hF (pullback.snd h A.v) Ω y
  have hbij := fib_bijOn (IsPullback.of_hasPullback h A.v) (Ω := Ω) y
  have hsum := finsum_mem_eq_of_bijOn (f := fun z => w Ω (z ≫ pullback.fst h A.v))
    (g := fun z' => w Ω z') _ hbij (fun _ _ => rfl)
  show _ = (∑ᶠ (z' : gp Ω ⟶ Z) (_ : z' ∈ fib h (y ≫ A.v)), w Ω z') • Sec.res y a
  rw [← hsum, finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Set.Finite.mem_toFinset] at hz
  rw [res_res]
  congr 2
private theorem self_r {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') (p : Z' ⟶ S) :
    pullback.fst h (𝟙 Z') ≫ h ≫ p = (pullback.snd h (𝟙 Z') ≫ p) ≫ 𝟙 S := by
  rw [Category.comp_id, ← Category.assoc, pullback.condition, Category.comp_id]
private theorem res_self {R : Type} [CommRing R] {F : Shv R} {Z Z' : Scheme.{0}} (h : Z ⟶ Z') (a : Sec F Z') :
    Sec.res (pullback.fst h (𝟙 Z')) (Sec.res h a) = Sec.res (pullback.snd h (𝟙 Z')) a := by
  rw [res_res, pullback.condition, Category.comp_id]
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution :
    SumComp → FibFin → FamPush := by
  intro hS hF q i Z Z' S h p _ _ w τ hτ
  refine ⟨famPush h p τ, ?_, ?_⟩
  · intro A a
    obtain ⟨b, hb, hbs⟩ := hτ (sqPush h p A) (Sec.res (pullback.snd h A.v) a)
    refine ⟨b, ?_, sum_push hS hF h p w A a b hbs⟩
    show (τ.deg 0).app (sqPush h p A)
      (Sec.res (pullback.snd h A.v) (Sec.map (resι (ZMod q) (tw q i)) a)) = _
    exact (congrArg ((τ.deg 0).app (sqPush h p A)) (map_res _ _ a)).symm.trans hb
  · intro n a
    let t : (sqPush h p (Sq.self p)).To (Sq.self (h ≫ p)) :=
      ⟨𝟙 S, pullback.fst h (𝟙 Z'), Category.id_comp _, Category.comp_id _, self_r h p⟩
    have hn : Sec.res (𝟙 S) ((τ.deg n).app (Sq.self (h ≫ p)) (Sec.res h a)) =
        (τ.deg n).app (sqPush h p (Sq.self p)) (Sec.res (pullback.fst h (𝟙 Z')) (Sec.res h a)) :=
      (τ.deg n).nat t (Sec.res h a)
    show (τ.deg n).app (sqPush h p (Sq.self p)) (Sec.res (pullback.snd h (𝟙 Z')) a) = _
    exact (congrArg ((τ.deg n).app (sqPush h p (Sq.self p))) (res_self h a).symm).trans
      (hn.symm.trans (res_id _))
end UpperTheory.Gal.TranscendenceTraces
