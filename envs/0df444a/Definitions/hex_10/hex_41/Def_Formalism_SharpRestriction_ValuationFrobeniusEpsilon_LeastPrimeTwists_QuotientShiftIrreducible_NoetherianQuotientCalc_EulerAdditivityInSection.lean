-- Prove2me | Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:58:36.733853+00:00
-- url     : https://prove2.me/theorems/104189ab-5dca-5471-a66f-5f5fcaeee39a
-- title:
--   Euler Additivity In Section
-- statement:
--   Definitions and structural lemmas for Euler Additivity In Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityInSection.lean

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
namespace E7
section Gr
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
def IsGrHom (G H : GMod B R k) (φ : G.M →ₗ[R] H.M) : Prop :=
  ∀ m, ∀ x ∈ G.gr m, φ x ∈ H.gr m
def IsGrHom.dsMap {G H : GMod B R k} {φ : G.M →ₗ[R] H.M} (hφ : IsGrHom G H φ) :
    (DirectSum (Deg k) fun i => G.gr i) →+ DirectSum (Deg k) fun i => H.gr i :=
  DirectSum.map fun i => ((φ.restrictScalars B).restrict (hφ i)).toAddMonoidHom
theorem IsGrHom.coe_dsMap {G H : GMod B R k} {φ : G.M →ₗ[R] H.M} (hφ : IsGrHom G H φ)
    (a : DirectSum (Deg k) fun i => G.gr i) :
    DirectSum.coeAddMonoidHom H.gr (hφ.dsMap a) = φ (DirectSum.coeAddMonoidHom G.gr a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [IsGrHom.dsMap, DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
theorem IsGrHom.strict {G H : GMod B R k} {φ : G.M →ₗ[R] H.M} (hφ : IsGrHom G H φ)
    (hG : DirectSum.IsInternal G.gr) (hH : DirectSum.IsInternal H.gr) {m : Deg k} {x : G.M}
    (hx : φ x ∈ H.gr m) : ∃ y ∈ G.gr m, φ y = φ x := by
  obtain ⟨a, rfl⟩ := hG.2 x
  have h : hφ.dsMap a = DirectSum.of (fun i => H.gr i) m ⟨_, hx⟩ := by
    apply hH.1
    rw [hφ.coe_dsMap, DirectSum.coeAddMonoidHom_of]
  have h2 := congrArg (fun b => ((b m : H.gr m) : H.M)) h
  simp only [DirectSum.of_eq_same] at h2
  refine ⟨a m, (a m).2, ?_⟩
  rw [← h2, IsGrHom.dsMap, DirectSum.map_apply]
  rfl
def sesOfExact {G' G H : GMod B R k} (f : G'.M →ₗ[R] G.M) (φ : G.M →ₗ[R] H.M)
    (hf : Function.Injective f) (hex : Function.Exact f φ)
    (hfgr : ∀ m, G'.gr m = (G.gr m).comap (f.restrictScalars B)) (hφ : IsGrHom G H φ)
    (hG : DirectSum.IsInternal G.gr) (hH : DirectSum.IsInternal H.gr) :
    SES G' G (H.sub (LinearMap.range φ)) where
  f := f
  g := φ.rangeRestrict
  inj := hf
  surj := φ.surjective_rangeRestrict
  exact y := by
    rw [← hex y]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  f_gr := hfgr
  g_gr m := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := z.2
      have hz' : φ x ∈ H.gr m := by
        rw [hx]
        exact hz
      obtain ⟨y, hy, hyx⟩ := hφ.strict hG hH hz'
      exact ⟨y, hy, Subtype.ext (hyx.trans hx)⟩
    · rintro ⟨y, hy, rfl⟩
      exact hφ m y hy
def sesOfKer {G H : GMod B R k} (N : Submodule R G.M) (φ : G.M →ₗ[R] H.M)
    (hN : ∀ y, φ y = 0 ↔ y ∈ N) (hφ : IsGrHom G H φ)
    (hG : DirectSum.IsInternal G.gr) (hH : DirectSum.IsInternal H.gr) :
    SES (G.sub N) G (H.sub (LinearMap.range φ)) :=
  sesOfExact (G' := G.sub N) N.subtype φ N.injective_subtype
    (fun y => by
      rw [hN y]
      exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩)
    (fun _ => rfl) hφ hG hH
end Gr
section Maps
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (F : GMod B R k) (s s' : R) (d d' : Deg k)
def phi1 : ((F.shift d).ann s' d').M →ₗ[R] (F.ann (s * s') (d + d')).M :=
  LinearMap.codRestrict (LinearMap.ker (LinearMap.lsmul R F.M (s * s')))
    (LinearMap.ker (LinearMap.lsmul R F.M s')).subtype (fun x => by
      have hx : s' • x.1 = 0 := x.2
      show (s * s') • x.1 = 0
      rw [mul_smul, hx, smul_zero])
def phi2 : (F.ann (s * s') (d + d')).M →ₗ[R] (F.ann s d).M :=
  LinearMap.codRestrict (LinearMap.ker (LinearMap.lsmul R F.M s))
    ((LinearMap.lsmul R F.M s').comp (LinearMap.ker (LinearMap.lsmul R F.M (s * s'))).subtype)
    (fun x => by
      have hx : (s * s') • x.1 = 0 := x.2
      show s • s' • x.1 = 0
      rw [← mul_smul, hx])
def phi3 : (F.ann s d).M →ₗ[R] ((F.shift d).quot s').M :=
  (LinearMap.range (LinearMap.lsmul R F.M s')).mkQ.comp
    (LinearMap.ker (LinearMap.lsmul R F.M s)).subtype
def phi4 : ((F.shift d).quot s').M →ₗ[R] (F.quot (s * s')).M :=
  Submodule.mapQ (LinearMap.range (LinearMap.lsmul R F.M s'))
    (LinearMap.range (LinearMap.lsmul R F.M (s * s'))) (LinearMap.lsmul R F.M s) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨x, mul_smul s s' x⟩)
def phi5 : (F.quot (s * s')).M →ₗ[R] (F.quot s).M :=
  Submodule.mapQ (LinearMap.range (LinearMap.lsmul R F.M (s * s')))
    (LinearMap.range (LinearMap.lsmul R F.M s)) LinearMap.id (by
      rintro _ ⟨x, rfl⟩
      exact ⟨s' • x, (mul_smul s s' x).symm⟩)
end Maps
section Main
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R) (F : GMod B R k) (s s' : R) (d d' : Deg k)
theorem ker5 (y : (F.quot (s * s')).M) :
    phi5 F s s' y = 0 ↔ y ∈ LinearMap.range (phi4 F s s' d) := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := (LinearMap.range (LinearMap.lsmul R F.M (s * s'))).mkQ_surjective y
    have h' : x ∈ LinearMap.range (LinearMap.lsmul R F.M s) :=
      (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨z, hz⟩ := h'
    have hz' : s • z = x := hz
    refine ⟨(LinearMap.range (LinearMap.lsmul R F.M s')).mkQ z, ?_⟩
    show (LinearMap.range (LinearMap.lsmul R F.M (s * s'))).mkQ (s • z) = _
    rw [hz']
  · rintro ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := (LinearMap.range (LinearMap.lsmul R F.M s')).mkQ_surjective w
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩
def ses5 : SES ((F.quot (s * s')).sub (LinearMap.range (phi4 F s s' d))) (F.quot (s * s'))
    (F.quot s) where
  f := (LinearMap.range (phi4 F s s' d)).subtype
  g := phi5 F s s'
  inj := Submodule.injective_subtype _
  surj y := by
    obtain ⟨x, rfl⟩ := (LinearMap.range (LinearMap.lsmul R F.M s)).mkQ_surjective y
    exact ⟨(LinearMap.range (LinearMap.lsmul R F.M (s * s'))).mkQ x, rfl⟩
  exact y := by
    rw [ker5 F s s' d]
    exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
  f_gr _ := rfl
  g_gr m := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(LinearMap.range (LinearMap.lsmul R F.M (s * s'))).mkQ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
end Main
end E7
end Formalism.MainNotions.V.Pf.V2.Calc


