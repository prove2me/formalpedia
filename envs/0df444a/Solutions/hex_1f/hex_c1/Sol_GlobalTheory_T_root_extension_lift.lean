-- Prove2me | solution 1 for GlobalTheory.T.root_extension_lift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:03:28.949952+00:00
-- url     : https://prove2.me/submissions/9e75a7e1-0f44-458d-93a1-2ef22c82a4b6

import Mathlib
import Definitions.hex_46.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLift
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Theorems.hex_e4.hex_a9.Thm_CrystallineSemistableComparison_B_le_pfil
import Theorems.hex_05.hex_ca.Thm_CrystallineSemistableComparison_PAlg_mapAcr_toAcr
import Theorems.hex_28.hex_96.Thm_CrystallineSemistableComparison_PAlg_oC_theta0
import Theorems.hex_19.hex_c2.Thm_CrystallineSemistableComparison_PAlg_sharpMap_eq
import Theorems.hex_b9.hex_81.Thm_CrystallineSemistableComparison_RL_u_mod
import Theorems.hex_b5.hex_e8.Thm_GlobalTheory_CompanionTheory_TowerAcr_finish
import Theorems.hex_48.hex_c0.Thm_GlobalTheory_CompanionTheory_TowerAcr_pow_mem_map
import Theorems.hex_59.hex_de.Thm_GlobalTheory_CompanionTheory_TowerAcr_pt_eq
import Theorems.hex_85.hex_f5.Thm_GlobalTheory_CompanionTheory_TowerAcr_toAcr_sub_mem
import Theorems.hex_36.hex_fa.Thm_GlobalTheory_T_period_ring_base_change_from_universal
import Theorems.hex_37.hex_f0.Thm_GlobalTheory_T_period_ring_universal_property
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace PAlg
variable (A B C : PAlg l)
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
namespace GlobalTheory.CompanionTheory.TowerAcr
theorem tower_acr {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {F : Fn O} {κ : O →+* OC l} {d : ℕ} {s : F.Small d}
    (𝒯 : Tower κ s) (k : Bool) (n : ℕ)
    (𝓛 : Lift s.a (fun k => (s.T k : s.R)) (bs l k n).R (bs l k n).I (κb κ k n))
    (δ : DividedPowers ((bs l k n).I.map 𝓛.i)) (hδ : IsDPMorphism (bs l k n).γ δ 𝓛.i) (hp : (bs l k n).p ≠ 0)
    (hn : IsNilpotent ((bs l k n).p : (bs l k n).R)) (X : RootExt l 𝓛.D 𝓛.t)
    (θ : liftObj s (b := bs l k n) rfl 𝓛 δ hδ hp hn ⟶ (gE F κ k n).obj 𝒯.obj) :
    n ≠ 0 → (∀ j, θ.φ (𝓛.t j) = 𝒯.A.toAcr n (WittVector.teichmuller l (𝒯.c j 0 : 𝒯.A.A))) →
    ∃ e : X.E →+* 𝒯.A.Acr n, Function.Bijective e ∧ (∀ z, e (algebraMap 𝓛.D X.E z) = θ.φ z) ∧
      ∀ j m, e (X.r j m) = 𝒯.A.toAcr n (WittVector.teichmuller l (𝒯.c j m : 𝒯.A.A)) := by
  intro hn0 ht
  have hl : l.Prime := Fact.out
  obtain ⟨⟨πb, hπb, -, hπb0, -⟩, -, -, -, -, hPb, -⟩ := GlobalTheory.T.period_ring_base_change_from_universal (base l) n
  obtain ⟨⟨πA, hπA, -, hπA0, -⟩, -, hJJ, -, -, -, -⟩ := GlobalTheory.T.period_ring_base_change_from_universal 𝒯.A n
  have hPP : 𝒯.A.PFil n = ((base l).PFil n).map (mapAcr 𝒯.A.fromBase n) := hJJ true
  let φ : 𝓛.D →+* 𝒯.A.Acr n := θ.φ
  have hφ : ∀ r, φ (𝓛.i r) = mapAcr 𝒯.A.fromBase n r := θ.comm
  let τ : Fin d → ℕ → 𝒯.A.Acr n := fun j m => 𝒯.A.toAcr n (WittVector.teichmuller l (𝒯.c j m : 𝒯.A.A))
  have hτ : ∀ j m, τ j (m + 1) ^ l = τ j m := fun j m => by
    simp only [τ]
    rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, 𝒯.c_succ]
  obtain ⟨e, ⟨he0, her⟩, -⟩ := X.univ (𝒯.A.Acr n) φ τ (fun j => (ht j).symm) hτ
  have he : ∀ z, e (algebraMap 𝓛.D X.E z) = φ z := fun z => RingHom.congr_fun he0 z

  let h : (base l).Acr n →+* X.E := (algebraMap 𝓛.D X.E).comp 𝓛.i
  have hh : ∀ x, e (h x) = mapAcr 𝒯.A.fromBase n x := fun x => (he _).trans (hφ x)
  let J : Ideal X.E := ((base l).PFil n).map h
  have hIle : (JJ k (base l) n).map 𝓛.i ≤ J.comap (algebraMap 𝓛.D X.E) :=
    Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_map_of_mem h (le_pfil k (base l) n hx)
  let qJ : 𝓛.D ⧸ (JJ k (base l) n).map 𝓛.i →+* X.E ⧸ J := Ideal.quotientMap J (algebraMap 𝓛.D X.E) hIle
  let g0 : s.R →+* X.E ⧸ J := qJ.comp 𝓛.j
  let qh : (base l).Acr n ⧸ (base l).PFil n →+* X.E ⧸ J := Ideal.quotientMap J h Ideal.le_comap_map
  let o : Ob l →+* X.E ⧸ J := qh.comp πb
  have ho : ∀ a, o a = Ideal.Quotient.mk J (h ((base l).toAcr n (WittVector.teichmuller l a))) := fun a => by
    change qh (πb a) = _
    rw [hπb]; rfl
  have hg0 : ∀ r z, Ideal.Quotient.mk ((JJ k (base l) n).map 𝓛.i) z = 𝓛.j r →
      Ideal.Quotient.mk J (algebraMap 𝓛.D X.E z) = g0 r := fun r z hz => by
    change _ = qJ (𝓛.j r)
    rw [← hz]; rfl
  have hκ : ∀ (x : O) (w : Ainf l), theta0 l w = κ x →
      Ideal.Quotient.mk (JJ k (base l) n) ((base l).toAcr n ((base l).sW w)) = κb κ k n x := fun x w hw => by
    change _ = uJ k (base l) n ((base l).oC (κ x))
    rw [← hw, oC_theta0]; rfl

  obtain ⟨f, ⟨hfs, hfg, hfc⟩, -⟩ := 𝒯.univ (X.E ⧸ J) o g0 (fun j m => Ideal.Quotient.mk J (X.r j m))
    (by change qh (πb (base l).pi) = 0; rw [hπb0, map_zero])
    (fun x w hw => by
      rw [← hg0 _ _ (𝓛.hj x _ (hκ x w hw)).symm, ho]
      refine Ideal.Quotient.eq.2 ?_
      have := Ideal.mem_map_of_mem h (toAcr_sub_mem (base l) n w)
      rw [map_sub] at this
      exact this)
    (fun j => by rw [X.r_zero]; exact hg0 _ _ (𝓛.hT j).symm)
    (fun j m => by rw [← map_pow, X.r_succ])
  obtain ⟨e', he'0, he'f⟩ := (GlobalTheory.T.period_ring_universal_property 𝒯.A n X.E h).1 f fun a => by
    rw [← ho]; exact RingHom.congr_fun hfs a
  have he'm : ∀ x, e' (mapAcr 𝒯.A.fromBase n x) = h x := fun x => RingHom.congr_fun he'0 x

  have hJle : J ≤ (𝒯.A.PFil n).comap e := Ideal.map_le_iff_le_comap.2 fun x hx => by
    rw [Ideal.mem_comap, Ideal.mem_comap, hh, hPP]
    exact Ideal.mem_map_of_mem _ hx
  have hPle : 𝒯.A.PFil n ≤ J.comap e' := by
    rw [hPP]
    refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, he'm]
    exact Ideal.mem_map_of_mem h hx
  let qe : X.E ⧸ J →+* 𝒯.A.Acr n ⧸ 𝒯.A.PFil n := Ideal.quotientMap _ e hJle
  let qe' : 𝒯.A.Acr n ⧸ 𝒯.A.PFil n →+* X.E ⧸ J := Ideal.quotientMap _ e' hPle
  let fac : 𝒯.A.Acr n ⧸ JJ k 𝒯.A n →+* 𝒯.A.Acr n ⧸ 𝒯.A.PFil n := Ideal.Quotient.factor (le_pfil k 𝒯.A n)
  let uP : 𝒯.A.U →+* 𝒯.A.Acr n ⧸ 𝒯.A.PFil n := fac.comp (uJ k 𝒯.A n)
  have huP : ∀ x, uP (𝒯.A.th x) = Ideal.Quotient.mk _ (𝒯.A.toAcr n x) := fun x => rfl
  have huPl : ∀ u v, u - v ∈ Ideal.span {(l : 𝒯.A.U)} → uP u = uP v := fun u v huv => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 huv
    rw [← sub_eq_zero, ← map_sub, ← hc, map_mul, map_natCast]
    have : ((l : 𝒯.A.Acr n ⧸ 𝒯.A.PFil n)) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (𝒯.A.PFil n))]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    rw [this, mul_zero]
  have hφg : ∀ r z, Ideal.Quotient.mk ((JJ k (base l) n).map 𝓛.i) z = 𝓛.j r →
      Ideal.Quotient.mk (𝒯.A.PFil n) (φ z) = uP (𝒯.g r) := fun r z hz => by
    have := pt_eq 𝒯 k n 𝓛 δ hδ hp hn θ r
    rw [← hz] at this
    exact congrArg fac this
  have hqg : ∀ r, qe (g0 r) = uP (𝒯.g r) := fun r => by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (𝓛.j r)
    rw [← hg0 r z hz, ← hφg r z hz]
    change Ideal.Quotient.mk _ (e (algebraMap _ _ z)) = _
    rw [he]
  have hπ : qe.comp f = πA := by
    obtain ⟨f2, -, uniq⟩ := 𝒯.univ (𝒯.A.Acr n ⧸ 𝒯.A.PFil n) (πA.comp 𝒯.A.s) (uP.comp 𝒯.g)
      (fun j m => Ideal.Quotient.mk _ (τ j m)) hπA0
      (fun x w hw => by
        have e1 : 𝒯.g (s.a x) = 𝒯.A.th (𝒯.A.sW w) :=
          (RingHom.congr_fun 𝒯.hg x).trans (by rw [RingHom.comp_apply, ← hw, oC_theta0])
        change uP (𝒯.g (s.a x)) = πA (𝒯.A.s (w.coeff 0))
        rw [e1, huP, hπA]
        exact Ideal.Quotient.eq.2 (toAcr_sub_mem 𝒯.A n w))
      (fun j => by
        change _ = uP (𝒯.g (s.T j))
        rw [← 𝒯.c_sharp]
        exact (huP _).symm)
      (fun j m => by rw [← map_pow, hτ])
    refine (uniq _ ⟨?_, fun r a ha => ?_, fun j m => ?_⟩).trans
      (uniq πA ⟨rfl, fun r a ha => ?_, fun j m => hπA _⟩).symm
    · refine RingHom.ext fun a => ?_
      change qe (f (𝒯.A.s a)) = πA (𝒯.A.s a)
      have h3 : f (𝒯.A.s a) = o a := RingHom.congr_fun hfs a
      rw [h3, ho, hπA]
      change Ideal.Quotient.mk _ (e (h _)) = _
      rw [hh, mapAcr_toAcr, mapW, WittVector.map_teichmuller]
      rfl
    · change qe (f a) = uP (𝒯.g r)
      rw [hfg r a ha, hqg]
    · change qe (f (𝒯.c j m : 𝒯.A.A)) = _
      rw [hfc]
      change Ideal.Quotient.mk _ (e (X.r j m)) = _
      rw [her]
    · change πA a = uP (𝒯.g r)
      rw [hπA, ← huPl _ _ ha]
      exact (huP _).symm
  have h1 : ∀ y, e (e' y) = y := fun y => by
    have h4 := (GlobalTheory.T.period_ring_universal_property 𝒯.A n (𝒯.A.Acr n) (mapAcr 𝒯.A.fromBase n)).2 (e.comp e') (RingHom.id _)
      (RingHom.ext fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, he'm, hh]) (RingHom.id_comp _)
      (fun a => by
        rw [← hPP]
        refine Ideal.Quotient.eq.1 ?_
        have h5 : Ideal.Quotient.mk (𝒯.A.PFil n) (e (e' (𝒯.A.toAcr n (WittVector.teichmuller l a)))) =
            qe (Ideal.Quotient.mk J (e' (𝒯.A.toAcr n (WittVector.teichmuller l a)))) := rfl
        change Ideal.Quotient.mk (𝒯.A.PFil n) (e (e' (𝒯.A.toAcr n (WittVector.teichmuller l a)))) = _
        rw [h5, he'f a]
        exact (RingHom.congr_fun hπ a).trans (hπA a))
    exact RingHom.congr_fun h4 y
  have hln : (l : X.E) ^ n = 0 := by
    rw [← map_natCast h, ← map_pow, (base l).pow_l_acr n, map_zero]
  have h2 : ∀ x, e' (e x) = x := finish 𝓛 hl hn0 X J hln
    (pow_mem_map hl h _ fun x hx => (hPb x hx).2)
    (fun x hx => Ideal.mem_map_of_mem h (le_pfil k (base l) n hx)) g0 hg0 φ e' τ hτ ht
    (fun x => by rw [hφ, he'm]; rfl)
    (fun j m => by
      refine Ideal.Quotient.eq.1 ?_
      rw [he'f, hfc])
    (fun r z hz => by
      obtain ⟨a, ha⟩ := (RL.u_mod 𝒯.A).1 (Ideal.Quotient.mk _ (𝒯.g r))
      rw [sharpMap_eq] at ha
      have ha' : 𝒯.A.sharp a - 𝒯.g r ∈ Ideal.span {(l : 𝒯.A.U)} := by
        have h6 := Ideal.Quotient.eq.1 ha
        rwa [pow_one] at h6
      rw [← hfg r a ha']
      have e2 : Ideal.Quotient.mk J (e' (φ z)) = qe' (Ideal.Quotient.mk _ (φ z)) := rfl
      rw [e2, hφg r z hz, ← huPl _ _ ha', ← he'f a]
      exact congrArg qe' (huP _))
    e he her
  exact ⟨e, Function.bijective_iff_has_inverse.2 ⟨e', h2, h1⟩, he, her⟩
end GlobalTheory.CompanionTheory.TowerAcr
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
set_option maxHeartbeats 1000000
theorem solution : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {F : Fn O} {κ : O →+* OC l} {d : ℕ} {s : F.Small d} (𝒯 : Tower κ s) (k : Bool) (n : ℕ) (𝓛 : Lift s.a (fun k => (s.T k : s.R)) (bs l k n).R (bs l k n).I (κb κ k n)) (δ : DividedPowers ((bs l k n).I.map 𝓛.i)) (hδ : IsDPMorphism (bs l k n).γ δ 𝓛.i) (hp : (bs l k n).p ≠ 0) (hn : IsNilpotent ((bs l k n).p : (bs l k n).R)) (X : RootExt l 𝓛.D 𝓛.t) (θ : liftObj s (b := bs l k n) rfl 𝓛 δ hδ hp hn ⟶ (gE F κ k n).obj 𝒯.obj), n ≠ 0 → (∀ j, θ.φ (𝓛.t j) = 𝒯.A.toAcr n (WittVector.teichmuller l (𝒯.c j 0 : 𝒯.A.A))) → ∃ e : X.E →+* 𝒯.A.Acr n, Function.Bijective e ∧ (∀ z, e (algebraMap 𝓛.D X.E z) = θ.φ z) ∧ ∀ j m, e (X.r j m) = 𝒯.A.toAcr n (WittVector.teichmuller l (𝒯.c j m : 𝒯.A.A)) := by
  first | exact @GlobalTheory.CompanionTheory.TowerAcr.tower_acr | exact GlobalTheory.CompanionTheory.TowerAcr.tower_acr | (intros; apply GlobalTheory.CompanionTheory.TowerAcr.tower_acr <;> assumption)
