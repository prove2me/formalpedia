-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_stalk_eq_zero_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:13:17.160588+00:00
-- url     : https://prove2.me/submissions/3f37172b-b312-42e1-85f2-63437dd400ef

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_d7.hex_22.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_le
import Theorems.hex_3b.hex_ac.Thm_WeilConjectures_Etale_RfShriek_vanishing
import Theorems.hex_6f.hex_c3.Thm_WeilConjectures_PoincareDuality_shriekGen_torsion
import Theorems.hex_ce.hex_56.Thm_WeilConjectures_CompactTrace_baseChange_equiv_natural
import Theorems.hex_b8.hex_7f.Thm_WeilConjectures_CompactTrace_baseChange_equiv_transport
import Theorems.hex_23.hex_17.Thm_WeilConjectures_CompactTrace_compact_trace_geometric_fiber
import Theorems.hex_76.hex_c0.Thm_WeilConjectures_CompactTrace_nested_trace_base_change
import Theorems.hex_71.hex_99.Thm_WeilConjectures_Etale_elemFib_geometric_fibre_data
import Theorems.hex_86.hex_f0.Thm_WeilConjectures_Etale_hcMap_shriekGenMap_eq_zero_of_restriction
import Theorems.hex_66.hex_af.Thm_WeilConjectures_Etale_sheafH_shriek_etaleAug_eq_zero_of_hcMap
import Theorems.hex_10.hex_ba.Thm_WeilConjectures_Etale_shriekGenMap_conj_etaleAug

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_stalk_eq_zero_finiteType`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma lam_nsmul_eq_zero (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end WeilConjectures.PoincareDuality.ConstKill
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

open WeilConjectures WeilConjectures.Etale in

/-- Vanishing of stalks over a finitely generated base -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (hℓ : IsUnit (ℓ : A)) (D : ElemFibData A) {W W₀ V : Scheme.{0}}
    (a : W ⟶ D.X) [IsOpenImmersion a] [SmoothOfRelativeDimension 1 (a ≫ D.f)] [IsAffine W]
    (J : W₀ ⟶ W) [AlgebraicGeometry.Etale J] [IsAffine W₀] (g : V ⟶ W₀) [AlgebraicGeometry.Etale g]
    [IsAffine V] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))
    (hs : ∀ y : Ω, ∃ p : Polynomial A, p.map (Spec.preimage t).hom ≠ 0 ∧
      (p.map (Spec.preimage t).hom).eval y = 0) (ν : ℕ)
    (hE : ∀ v, 1 ≤ v → v ≤ 2 → ∀ z,
      pullbackH (pullback.snd g (pullback.fst J (pullback.fst a (pullback.fst D.f t))))
        (Lam.{0} ℓ ν) v z = 0) :
    ∀ q, q ≠ 2 → (Scheme.pointSmallEtale t).sheafFiber.map
      ((RfShriek.higher a D.f q).map (shriekGenMap ℓ J g ν)) = 0 := by
  intro q hq
  have hPf : IsProper D.f := by rw [← D.fac]; infer_instance
  rcases Nat.lt_or_gt_of_ne hq with hq2 | hq2
  ·
    let Λ := Lam.{0} ℓ ν
    obtain ⟨hprop, Zc, i, hi, e, he, hsm⟩ := WeilConjectures.Etale.elemFib_geometric_fibre_data D a t
    let as := pullback.snd a (pullback.fst D.f t)
    let Js := pullback.snd J (pullback.fst a (pullback.fst D.f t))
    let hs' := pullback.snd g (pullback.fst J (pullback.fst a (pullback.fst D.f t)))

    have hpb : IsPullback (pullback.fst a (pullback.fst D.f t)) (as ≫ pullback.snd D.f t) (a ≫ D.f) t :=
      (IsPullback.of_hasPullback a (pullback.fst D.f t)).paste_vert (IsPullback.of_hasPullback D.f t)
    have : IsAffineHom (as ≫ pullback.snd D.f t) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom) hpb inferInstance
    have : IsAffine (pullback a (pullback.fst D.f t)) := isAffine_of_isAffineHom (as ≫ pullback.snd D.f t)
    have : IsAffineHom Js := inferInstanceAs (IsAffineHom (pullback.snd _ _))
    have : IsAffine (pullback J (pullback.fst a (pullback.fst D.f t))) := isAffine_of_isAffineHom Js
    have hℓΩ : (ℓ : Ω) ≠ 0 := by
      have := hℓ.map (Spec.preimage t).hom
      rw [map_natCast] at this
      exact this.ne_zero
    have H3 := WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_restriction ℓ hℓΩ
      (pullback.snd D.f t) i (Js ≫ e.hom) hs' ν (fun s h1 h2 z ↦ hE s h1 h2 z)
    have H4 := WeilConjectures.Etale.sheafH_shriek_etaleAug_eq_zero_of_hcMap ℓ i as e he Js hs' ν q
      (H3 q hq2)
    have hn : 0 < ℓ ^ (ν + 1) := pow_pos (Fact.out : ℓ.Prime).pos _
    have hΛ := WeilConjectures.PoincareDuality.ConstKill.lam_nsmul_eq_zero ℓ ν
    obtain ⟨eU₂, -, h₂, -, -⟩ := WeilConjectures.CompactTrace.compact_trace_geometric_fiber D K a J t
      hs q Λ _ hn hΛ
    obtain ⟨eU₁', -, h₁', -, -⟩ := WeilConjectures.CompactTrace.compact_trace_geometric_fiber D K a
      (g ≫ J) t hs q Λ _ hn hΛ
    let ψ : (shriek a).obj ((shriek J).obj ((shriek g).obj (const V Λ))) ≅
        WeilConjectures.CompactTrace.sourceCoefficient a (g ≫ J) Λ :=
      (shriek a).mapIso ((shriekCompIso g J).app (const V Λ)).symm
    obtain ⟨e₁, h₁⟩ := WeilConjectures.CompactTrace.baseChange_equiv_transport D.f t q ψ
      (WeilConjectures.CompactTrace.sourceFiberIso a (g ≫ J) (pullback.fst D.f t) Λ) eU₁' h₁'
      (WeilConjectures.CompactTrace.nestedFiberIso a J g (pullback.fst D.f t) Λ)
    have hnat := WeilConjectures.CompactTrace.baseChange_equiv_natural D.f t q
      ((shriek a).map ((shriek J).map (etaleAug g Λ)))
      (WeilConjectures.CompactTrace.nestedFiberIso a J g (pullback.fst D.f t) Λ)
      (WeilConjectures.CompactTrace.sourceFiberIso a J (pullback.fst D.f t) Λ)
      ((shriek as).map ((shriek Js).map (etaleAug hs' Λ)))
      (WeilConjectures.CompactTrace.nested_trace_base_change a J g (pullback.fst D.f t) Λ)
      e₁ eU₂ h₁ h₂
    have hst : (Scheme.pointSmallEtale t).sheafFiber.map
        ((higherDirectImage D.f q).map ((shriek a).map ((shriek J).map (etaleAug g Λ)))) = 0 := by
      ext y
      apply eU₂.injective
      rw [hnat y, H4]
      simp
    obtain ⟨α, β, hcj⟩ := WeilConjectures.Etale.shriekGenMap_conj_etaleAug ℓ J g ν
    have hst' : (Scheme.pointSmallEtale t).sheafFiber.map ((RfShriek.higher a D.f q).map
        ((shriek J).map (etaleAug g (WeilConjectures.Etale.TorsionColim.zmodAb (ℓ ^ (ν + 1)))))) = 0 := hst
    rw [hcj, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hst',
      Limits.zero_comp, Limits.comp_zero]
  ·
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
    have hZ : IsZero ((RfShriek.higher a D.f q).obj (shriekGen ℓ J ν)) := by
      refine RfShriek.vanishing a D.f K (WeilConjectures.PoincareDuality.FundSucc.locallyProjective_elemFib K D)
        1 (fun s ↦ ?_) ℓ ?_ _ ⟨ν + 1, shriekGen_torsion ℓ J ν⟩ q (by omega)
      · exact SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (a ≫ D.f) 1 s
      · have := hℓ.map (Scheme.ΓSpecIso (.of A)).inv.hom
        rwa [map_natCast] at this
    rw [hZ.eq_of_tgt ((RfShriek.higher a D.f q).map (shriekGenMap ℓ J g ν)) 0, Functor.map_zero]
end

end
