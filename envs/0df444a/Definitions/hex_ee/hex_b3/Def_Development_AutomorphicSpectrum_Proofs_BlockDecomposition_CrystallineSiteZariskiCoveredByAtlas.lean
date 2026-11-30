-- Prove2me | Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:57:11.385381+00:00
-- url     : https://prove2.me/theorems/eeb38c66-02cc-5a91-b6a3-ad35ab99fb4c
-- title:
--   Crystalline Site Zariski Covered By Atlas
-- statement:
--   Definitions and structural lemmas for Crystalline Site Zariski Covered By Atlas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineSiteZariskiCoveredByAtlas.lean

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_d2.hex_8f.Thm_GlobalTheory_CompanionTheory_JLiftDP_dpFlat
import Theorems.hex_ca.hex_14.Thm_GlobalTheory_CompanionTheory_PDMap_extended_dividedPowers
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
namespace GlobalTheory.CompanionTheory.ThickZar
variable {O : Type} [CommRing O] {F : Fn O} {b : Base} {ht : b.t = 1} {κ : O →+* b.R ⧸ b.I}
def push (T : Thick (F.cr b ht κ)) {B' : Type} [CommRing B'] (g : T.B →+* B') (δ' : DividedPowers (T.J.map g))
    (hg : IsDPMorphism T.δ δ' g) : Thick (F.cr b ht κ) where
  B := B'
  i := g.comp T.i
  J := T.J.map g
  δ := δ'
  adm := ⟨fun h => by simpa using (T.adm.1 h).map g, fun h => by
    obtain ⟨n, hn⟩ := T.adm.2 h
    exact ⟨n, by rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.zero_eq_bot]⟩⟩
  compat := IsDPMorphism.comp δ' hg T.compat
  α := ()
  y := (F.cr b ht κ).Pt.map (CommRingCat.ofHom (Ideal.quotientMap (T.J.map g) g Ideal.le_comap_map)) T.y
  inα := trivial
  w r := by
    rw [(F.cr b ht κ).str_map]
    change (Ideal.quotientMap (T.J.map g) g Ideal.le_comap_map) ((F.cr b ht κ).str T.y (Ideal.Quotient.mk _ r)) = _
    rw [T.w]; rfl
  x j := j.elim
  v j := j.elim
  s := Units.map g.toMonoidHom T.s
  hx j := j.elim
  hs := by
    have h := congrArg g T.hs
    have e : ∏ j, T.x j = 1 := Finset.prod_of_isEmpty (ι := Empty) _
    rw [e, map_one, map_mul] at h
    exact (Finset.prod_of_isEmpty (ι := Empty) _).trans h
  hv := by
    have h := T.hv
    have e : ∏ j, T.v j = 1 := Finset.prod_of_isEmpty (ι := Empty) _
    rw [e] at h
    refine Eq.trans ?_ (Finset.prod_of_isEmpty (ι := Empty) _).symm
    ext
    have h' := congrArg (fun u : (T.B ⧸ T.J)ˣ => Ideal.quotientMap (T.J.map g) g Ideal.le_comap_map (u : T.B ⧸ T.J)) h
    simpa using h'
def pushHom (T : Thick (F.cr b ht κ)) {B' : Type} [CommRing B'] (g : T.B →+* B') (δ' : DividedPowers (T.J.map g))
    (hg : IsDPMorphism T.δ δ' g) : T ⟶ push T g δ' hg where
  φ := g
  u j := j.elim
  comm _ := rfl
  dp := hg
  hle := Ideal.le_comap_map
  pt := rfl
  hx j := j.elim
  hs := by
    have e : ∏ j : (F.cr b ht κ).ι, ((j.elim : (push T g δ' hg).Bˣ)) = 1 := Finset.prod_of_isEmpty (ι := Empty) _
    rw [e, one_mul]; rfl
  hv j := j.elim
def pushDesc (T : Thick (F.cr b ht κ)) {B' : Type} [CommRing B'] (g : T.B →+* B') (δ' : DividedPowers (T.J.map g))
    (hg : IsDPMorphism T.δ δ' g) {T'' : Thick (F.cr b ht κ)} (ψ : T ⟶ T'') (χ : B' →+* T''.B) (h : χ.comp g = ψ.φ) :
    push T g δ' hg ⟶ T'' :=
  have hdp : IsDPMorphism δ' T''.δ χ := (GlobalTheory.CompanionTheory.PDMap.extended_dividedPowers T.δ g δ' hg).2 T''.δ χ (h ▸ ψ.dp)
  have hle : T.J.map g ≤ T''.J.comap χ := Ideal.map_le_iff_le_comap.1 hdp.1
  have e2 : CommRingCat.ofHom (Ideal.quotientMap (T.J.map g) g Ideal.le_comap_map) ≫
      CommRingCat.ofHom (Ideal.quotientMap T''.J χ hle) = CommRingCat.ofHom (Ideal.quotientMap T''.J ψ.φ ψ.hle) := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (χ (g x)) = Ideal.Quotient.mk _ (ψ.φ x)
    rw [← RingHom.comp_apply χ g, h]
  { φ := χ
    u := fun j => j.elim
    comm := fun r => by
      change χ (g (T.i r)) = _
      rw [← RingHom.comp_apply χ g, h]; exact ψ.comm r
    dp := hdp
    hle := hle
    pt := by
      refine Eq.trans ?_ ψ.pt
      change (F.cr b ht κ).Pt.map _ ((F.cr b ht κ).Pt.map _ T.y) = (F.cr b ht κ).Pt.map _ T.y
      rw [← e2, Functor.map_comp]
      rfl
    hx := fun j => j.elim
    hs := by
      have e : ∏ j : (F.cr b ht κ).ι, ((j.elim : T''.Bˣ)) = 1 := Finset.prod_of_isEmpty (ι := Empty) _
      rw [e, one_mul, ψ.hs]
      have e' : ∏ j, ψ.u j = 1 := Finset.prod_of_isEmpty (ι := Empty) _
      rw [e', one_mul]
      ext
      change ψ.φ _ = χ (g _)
      rw [← RingHom.comp_apply χ g, h]
    hv := fun j => j.elim }
def locT (T : Thick (F.cr b ht κ)) (a : T.B) : Thick (F.cr b ht κ) :=
  push T (algebraMap T.B (Localization.Away a))
    (Classical.choose (GlobalTheory.CompanionTheory.JLiftDP.dpFlat T.B (Localization.Away a) T.J T.δ))
    (Classical.choose_spec (GlobalTheory.CompanionTheory.JLiftDP.dpFlat T.B (Localization.Away a) T.J T.δ))
def locHom (T : Thick (F.cr b ht κ)) (a : T.B) : T ⟶ locT T a :=
  pushHom T (algebraMap T.B (Localization.Away a))
    (Classical.choose (GlobalTheory.CompanionTheory.JLiftDP.dpFlat T.B (Localization.Away a) T.J T.δ))
    (Classical.choose_spec (GlobalTheory.CompanionTheory.JLiftDP.dpFlat T.B (Localization.Away a) T.J T.δ))
theorem unit_of_mem (T : Thick (F.cr b ht κ)) {m : ℕ} (f : Fin m → T.B) (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S) :
    IsUnit ((locHom T (∏ k ∈ S, f k)).φ (f k)) := by
  have h : IsUnit (algebraMap T.B (Localization.Away (∏ k ∈ S, f k)) (∏ k ∈ S, f k)) :=
    IsLocalization.Away.algebraMap_isUnit _
  exact isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem f hk)) h
theorem pdPow_locT (T : Thick (F.cr b ht κ)) (a : T.B) (r : ℕ) :
    (locT T a).pdPow r = (T.pdPow r).map (algebraMap T.B (Localization.Away a)) :=
  (GlobalTheory.CompanionTheory.PDMap.extended_dividedPowers T.δ (algebraMap T.B (Localization.Away a)) _
    (Classical.choose_spec (GlobalTheory.CompanionTheory.JLiftDP.dpFlat T.B (Localization.Away a) T.J T.δ))).1 r
theorem loc_surj (T : Thick (F.cr b ht κ)) (a : T.B) (r : ℕ) (y : Localization.Away a)
    (hy : y ∈ (T.pdPow r).map (algebraMap T.B (Localization.Away a))) :
    ∃ (n : ℕ) (x : T.B), x ∈ T.pdPow r ∧
      algebraMap T.B (Localization.Away a) (a ^ n) * y = algebraMap T.B (Localization.Away a) x := by
  obtain ⟨⟨x, s⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers a) _).1 hy
  obtain ⟨n, hn⟩ := s.2
  refine ⟨n, x.1, x.2, ?_⟩
  have hn' : a ^ n = s := hn
  rw [mul_comm, hn']
  exact hx
section Mod
variable {Λ : Type} [CommRing Λ] (c : Λ →+* b.R) (r : ℕ)
def mulR (T : Thick (F.cr b ht κ)) : T.B →+* Module.End Λ ((pdS (F.cr b ht κ) c r).fn.obj T) where
  toFun a :=
    { toFun := fun x => ⟨(show T.B from a * (show T.B from x.1)), (T.pdPow r).mul_mem_left a x.2⟩
      map_add' := fun x y => Subtype.ext (mul_add a (show T.B from x.1) (show T.B from y.1))
      map_smul' := fun e x => Subtype.ext (mul_left_comm a (T.i (c e)) (show T.B from x.1)) }
  map_one' := LinearMap.ext fun x => Subtype.ext (one_mul (show T.B from x.1))
  map_mul' a a' := LinearMap.ext fun x => Subtype.ext (mul_assoc a a' (show T.B from x.1))
  map_zero' := LinearMap.ext fun x => Subtype.ext (zero_mul (show T.B from x.1))
  map_add' a a' := LinearMap.ext fun x => Subtype.ext (add_mul a a' (show T.B from x.1))
def locMod (T : Thick (F.cr b ht κ)) {m : ℕ} (f : Fin m → T.B) (hf : Ideal.span (Set.range f) = ⊤) :
    LocMod (pdS (F.cr b ht κ) c r).fn T (fun S => locT T (∏ k ∈ S, f k)) (fun S => locHom T (∏ k ∈ S, f k)) where
  Λ := T.B
  f := f
  span := hf
  ρ₀ := mulR c r T
  ρ S := (mulR c r (locT T (∏ k ∈ S, f k))).comp (locHom T (∏ k ∈ S, f k)).φ
  lam_ρ S a x := Subtype.ext (map_mul (locHom T (∏ k ∈ S, f k)).φ a (show T.B from x.1))
  tr_ρ S S' t ht' a x := by
    have e : t.φ.comp (locHom T (∏ k ∈ S, f k)).φ = (locHom T (∏ k ∈ S', f k)).φ := congrArg Thick.Hom.φ ht'
    refine Subtype.ext ?_
    change t.φ ((locHom T (∏ k ∈ S, f k)).φ a * (show (locT T (∏ k ∈ S, f k)).B from x.1)) =
      (locHom T (∏ k ∈ S', f k)).φ a * t.φ (show (locT T (∏ k ∈ S, f k)).B from x.1)
    rw [map_mul, ← RingHom.comp_apply t.φ, e]
  unit S k hk := by
    have hu : IsUnit ((locHom T (∏ k ∈ S, f k)).φ (f k)) := unit_of_mem T f S hk
    obtain ⟨u, hu⟩ := hu
    have hinv : ∀ y : ((pdS (F.cr b ht κ) c r).fn.obj (locT T (∏ k ∈ S, f k))),
        mulR c r _ (↑u : (locT T (∏ k ∈ S, f k)).B) (mulR c r _ (↑u⁻¹ : (locT T (∏ k ∈ S, f k)).B) y) = y := fun y => by
      rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one, Module.End.one_apply]
    have hinv' : ∀ y : ((pdS (F.cr b ht κ) c r).fn.obj (locT T (∏ k ∈ S, f k))),
        mulR c r _ (↑u⁻¹ : (locT T (∏ k ∈ S, f k)).B) (mulR c r _ (↑u : (locT T (∏ k ∈ S, f k)).B) y) = y := fun y => by
      rw [← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one, Module.End.one_apply]
    change Function.Bijective (mulR c r _ ((locHom T (∏ k ∈ S, f k)).φ (f k)))
    rw [← hu]
    exact ⟨Function.LeftInverse.injective hinv', Function.RightInverse.surjective hinv⟩
  surj S y := by
    obtain ⟨n, x, hx, e⟩ := loc_surj T (∏ k ∈ S, f k) r y.1 ((pdPow_locT T _ r).le y.2)
    exact ⟨n, ⟨x, hx⟩, Subtype.ext e⟩
  ker S x hx := by
    have h0 : algebraMap T.B (Localization.Away (∏ k ∈ S, f k)) (show T.B from x.1) = 0 := congrArg Subtype.val hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (∏ k ∈ S, f k)) _ _).1 h0
    exact ⟨n, Subtype.ext hn⟩
end Mod
end GlobalTheory.CompanionTheory.ThickZar


