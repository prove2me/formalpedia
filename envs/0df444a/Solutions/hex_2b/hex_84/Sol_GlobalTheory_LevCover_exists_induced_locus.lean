-- Prove2me | solution 1 for GlobalTheory.LevCover.exists_induced_locus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:01:51.146689+00:00
-- url     : https://prove2.me/submissions/ee0d80b4-6cdc-4ed7-8c45-bdb0c1dcf8b3

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_fe.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsInducedLocus
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_LevCover_M_pos
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_c9.Thm_GlobalTheory_LevCover_ev_pow_div
import Theorems.hex_ae.hex_40.Thm_GlobalTheory_LevCover_exists_adjust
import Theorems.hex_67.hex_77.Thm_GlobalTheory_LevCover_exists_full
import Theorems.hex_92.hex_5d.Thm_GlobalTheory_LevCover_exists_image
import Theorems.hex_3e.hex_24.Thm_GlobalTheory_LevCover_exists_of_level
import Theorems.hex_eb.hex_3e.Thm_GlobalTheory_LevCover_exists_root_ext
import Theorems.hex_4b.hex_de.Thm_GlobalTheory_LevCover_zeta_pow_div
import Theorems.hex_f0.hex_82.Thm_GlobalTheory_tateIso_ev_pow
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {S : Scheme.{0}}
variable {l : Level H}
namespace GlobalTheory.LevCover
theorem _root_.solution {B : Type} [Field B] {b : Base l B} {s : S ⟶ Sp B} (o : Obj D l b s) (l₂ : Level H)
    (b₂ : Base l₂ B)
    (hν : ∀ (g : Sim D) (n m : ℕ), 0 < n → 0 < m → (n : ℤ) ∣ g.ν (n * m) - g.ν n ∧ IsCoprime (g.ν n) (n : ℤ))
    (hL : ∀ (N : ℕ) (f : D.La →ₗ[𝓞 E] D.La) (ν : ℤ), 0 < N → IsCoprime ν (N : ℤ) →
      (∀ a b, (N : ℤ) ∣ D.EF (f a) (f b) - ν * D.EF a b) →
      ∃ g : Sim D, (∀ a, D.ModN N (g.f N a - f a)) ∧ (N : ℤ) ∣ g.ν N - ν)
    (hM : ∀ (l : Level H) (N : ℕ) (ν : ℤ), 0 < N → IsCoprime ν (N : ℤ) → (l.A : ℤ) ∣ ν - 1 →
      ∃ g : Sim D, (N : ℤ) ∣ g.ν N - ν ∧
      (l.A : ℤ) ∣ g.ν l.A - 1 ∧ (∀ a, g.f l.M a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) ∧
      ∀ a, D.ModN l.A (g.f l.A a - a))
    (hT : ∀ n : ℕ, 0 < n → ∃ (Z : Over S) (et : D.La → (Z ⟶ o.t.G)), RepTors o.t.G n D.La Z et)
    (hW : ∀ (N : ℕ), 0 < N → ∀ (T : Over S) (x y : T ⟶ o.t.G) (c : Γ(T.left, ⊤)ˣ), IsUnit (N : Γ(T.left, ⊤)) →
      x ^ N = 1 → y ^ N = 1 → c ^ N = 1 → ClopenCond T fun _ h =>
        Out.WeilIs o.t.G o.t.PP.L N (h ≫ x) (h ≫ y) (Units.map (h.left.appTop).hom.toMonoidHom c))
    {e : 𝓞 E} (he : e ∈ Mc l₂) {Z : Over S} [IsFinite Z.hom] [Etale Z.hom] (χ θ : D.La → (Z ⟶ o.t.G))
    (hext : ∀ (T : Over S) (u u' : T ⟶ Z), (∀ a, u ≫ χ a = u' ≫ χ a) → (∀ a, u ≫ θ a = u' ≫ θ a) → u = u')
    (hex : ∀ (T : Over S) (χ' θ' : D.La → (T ⟶ o.t.G)), (∀ a c, χ' (a + c) = χ' a * χ' c) →
      (∀ a, χ' a ^ l₂.M = 1) → (∀ a c, θ' (a + c) = θ' a * θ' c) → (∀ a, θ' a ^ l₂.A = 1) →
        ∃ h : T ⟶ Z, (∀ a, h ≫ χ a = χ' a) ∧ ∀ a, h ≫ θ a = θ' a) :
    ∃ U : Z.left.Opens, IsClosed (U : Set Z.left) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ S)
      (β : B →+* k), x ≫ s = spMap β → ∀ z : Over.mk x ⟶ Z, Set.range z.left ⊆ U ↔
        ∃ I : TateAt D o.t x, (I.ζ l₂.A : k) = β b₂.ζ ∧ (∀ a, z ≫ θ a = I.ev l₂.A a) ∧
          ∀ a, z ≫ χ a = I.ev l₂.M (e • a) := by
  have : CharZero B := ⟨fun m n h => by
    by_contra hne
    wlog hlt : n < m generalizing m n
    · exact this n m h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) hne)
    have := (b.unit (m - n) (by omega)).ne_zero
    rw [Nat.cast_sub hlt.le, h, sub_self] at this
    exact this rfl⟩
  have hN : 0 < l₂.M' := Nat.lcm_pos (M_pos l₂) l₂.A_pos
  have hAN : l₂.A ∣ l₂.M' := Nat.dvd_lcm_right _ _
  have hMN : l₂.M ∣ l₂.M' := Nat.dvd_lcm_left _ _
  generalize l₂.M' = N at hN hAN hMN
  obtain ⟨L, _, _, ξ, _, hξ, hξA⟩ := exists_root_ext B hN hAN b₂.ζ_prim
  obtain ⟨ZN, et, R⟩ := hT N hN
  obtain ⟨W, α, _, _, hadd, hpow, HW⟩ := exists_full o.t s hN hξ.pow_eq_one R (hW N hN)
  obtain ⟨p, hp1, hp2⟩ := hex W (fun a => α (e • a) ^ (N / l₂.M)) (fun a => α a ^ (N / l₂.A))
    (fun a c => by rw [smul_add, hadd, mul_pow]) (fun a => by rw [← pow_mul, Nat.div_mul_cancel hMN, hpow])
    (fun a c => by rw [hadd, mul_pow]) (fun a => by rw [← pow_mul, Nat.div_mul_cancel hAN, hpow])
  obtain ⟨U, hU, HU⟩ := exists_image p
  refine ⟨U, hU, fun k _ _ x β hx z => (HU k x z).trans ?_⟩
  have hprim : ∀ β' : L →+* k, IsPrimitiveRoot (Units.map β'.toMonoidHom ξ) N := fun β' =>
    hξ.map_of_injective (Units.map_injective β'.injective)
  have hval : ∀ β' : L →+* k, β'.comp (algebraMap B L) = β →
      ((Units.map β'.toMonoidHom ξ ^ (N / l₂.A) : kˣ) : k) = β b₂.ζ := fun β' h => by
    rw [← h, RingHom.comp_apply, ← hξA, map_pow]
    rfl
  constructor
  · rintro ⟨w, rfl⟩
    have a1 : ∀ a c, w ≫ α (a + c) = w ≫ α a * w ≫ α c := fun a c => by rw [hadd, MonObj.comp_mul]
    have p1 : ∀ a, (w ≫ α a) ^ N = 1 := fun a => by rw [← MonObj.comp_pow, hpow, MonObj.comp_one]
    obtain ⟨β', hβ', h1, h2⟩ := (HW k x β hx (fun a => w ≫ α a) a1 p1).1 ⟨w, fun _ => rfl⟩
    obtain ⟨-, I₀, -⟩ := o.geom k x β hx
    obtain ⟨I, hI, hI'⟩ := exists_of_level hν N (hL N)
      (fun y y' c c' => weilIs_unique_fieldPoint _ _ _ o.t.PP.isLB k x N y y' c c') I₀ hN (hprim β')
      (fun a => w ≫ α a) a1 p1 h1 h2
    refine ⟨I, ?_, fun a => ?_, fun a => ?_⟩
    · rw [← zeta_pow_div I hN hAN, hI, hval β' hβ']
    · rw [Category.assoc, hp2, MonObj.comp_pow, ← hI', ev_pow_div I hN hAN]
    · rw [Category.assoc, hp1, MonObj.comp_pow, ← hI', ev_pow_div I hN hMN]
  · rintro ⟨I, h1, h2, h3⟩
    obtain ⟨β', hβ'⟩ : ∃ β' : L →+* k, β'.comp (algebraMap B L) = β := by
      letI : Algebra B k := β.toAlgebra
      exact ⟨(IsAlgClosed.lift : L →ₐ[B] k).toRingHom, (IsAlgClosed.lift : L →ₐ[B] k).comp_algebraMap⟩
    obtain ⟨I', g1, g2, g3⟩ := exists_adjust hν l₂ N (hM l₂ N) I hN hAN (hprim β')
      (Units.ext ((hval β' hβ').trans h1.symm))
    obtain ⟨w, hw⟩ := (HW k x β hx (I'.ev N) (I'.add N) (tateIso_ev_pow I' hN)).2
      ⟨β', hβ', I'.lin N, fun a c => g1 ▸ I'.isom N hN a c⟩
    refine ⟨w, hext _ _ _ (fun a => ?_) fun a => ?_⟩
    · rw [Category.assoc, hp1, MonObj.comp_pow, hw, ev_pow_div I' hN hMN, h3,
        g3 _ (Submodule.smul_mem_smul he Submodule.mem_top)]
    · rw [Category.assoc, hp2, MonObj.comp_pow, hw, ev_pow_div I' hN hAN, h2, g2]
end GlobalTheory.LevCover
