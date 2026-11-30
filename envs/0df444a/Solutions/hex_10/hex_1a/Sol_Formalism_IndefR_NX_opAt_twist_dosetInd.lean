-- Prove2me | solution 1 for Formalism.IndefR.NX.opAt_twist_dosetInd
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:08:26.577231+00:00
-- url     : https://prove2.me/submissions/ecfc9e5c-c9af-4a22-8711-6103697a9cee

import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Mathlib.Tactic
import Theorems.hex_aa.hex_af.Thm_Formalism_UG_Final_HeckeActMem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Formalism.UG
open Formalism Formalism.IndefR Formalism.IndefR.NX

section
variable {G H : Type} [Group G] [Group H] {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]

theorem aux_out {K : Subgroup H} (a : H) : ∃ κ ∈ K, (QuotientGroup.mk a : H ⧸ K).out = a * κ := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K a
  exact ⟨h, h.2, hh⟩

theorem aux_right {K : Subgroup H} {f : H → k} (hf : IsBiInv K f) (x κ : H) (hκ : κ ∈ K) : f (x * κ) = f x := by
  have := hf 1 ⟨κ, hκ⟩ x
  simpa using this

theorem aux_fin {K : Subgroup H} (hK : IsCommensurated K) {f : H → k} (hf : f ∈ Hecke k K) :
    {x : H ⧸ K | f x.out ≠ 0}.Finite := by
  obtain ⟨-, S, hS⟩ := hf
  have key : ∀ s : H, (Set.range fun a : K => (QuotientGroup.mk ((a : H) * s) : H ⧸ K)).Finite := by
    intro s
    set L : Subgroup H := K.map (MulAut.conj s).toMonoidHom with hL
    have hidx : (L.subgroupOf K).index ≠ 0 := hK s
    have : (L.subgroupOf K).FiniteIndex := ⟨hidx⟩
    have hfinq : Finite (K ⧸ L.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
    let F : K ⧸ L.subgroupOf K → H ⧸ K :=
      Quotient.lift (fun a : K => (QuotientGroup.mk ((a : H) * s) : H ⧸ K)) (by
        intro a b hab
        have hab' : a⁻¹ * b ∈ L.subgroupOf K := QuotientGroup.leftRel_apply.mp hab
        rw [Subgroup.mem_subgroupOf, hL, Subgroup.mem_map] at hab'
        obtain ⟨c, hc, e⟩ := hab'
        apply QuotientGroup.eq.mpr
        have e' : s * c * s⁻¹ = (a : H)⁻¹ * (b : H) := by
          simpa [MulAut.conj_apply] using e
        have : ((a : H) * s)⁻¹ * ((b : H) * s) = c := by
          calc ((a : H) * s)⁻¹ * ((b : H) * s) = s⁻¹ * ((a : H)⁻¹ * (b : H)) * s := by group
            _ = c := by rw [← e']; group
        rw [this]; exact hc)
    refine (Set.finite_range F).subset ?_
    rintro x ⟨a, rfl⟩
    exact ⟨QuotientGroup.mk a, rfl⟩
  refine ((S.finite_toSet).biUnion (fun s _ => key s)).subset ?_
  intro x hx
  obtain ⟨s, hs, a, b, e⟩ := hS _ hx
  rw [Set.mem_iUnion₂]
  refine ⟨s, hs, a, ?_⟩
  conv_rhs => rw [← QuotientGroup.out_eq' x]
  apply QuotientGroup.eq.mpr
  rw [e]
  have : ((a : H) * s)⁻¹ * ((a : H) * s * (b : H)) = b := by group
  rw [this]; exact b.2

theorem aux_phi {ι : H →* G} {KH : Subgroup H} {φ : G → W} (hφ : RightInv (ι '' (KH : Set H)) φ) (g : G) (a κ : H) (hκ : κ ∈ KH) :
    φ (g * ι (a * κ)) = φ (g * ι a) := by
  rw [map_mul, ← mul_assoc]
  exact hφ _ _ ⟨κ, hκ, rfl⟩

theorem aux_phi_out {ι : H →* G} {KH : Subgroup H} {φ : G → W} (hφ : RightInv (ι '' (KH : Set H)) φ) (g : G) (a : H) :
    φ (g * ι (QuotientGroup.mk a : H ⧸ KH).out) = φ (g * ι a) := by
  obtain ⟨κ, hκ, e⟩ := aux_out (K := KH) a
  rw [e]; exact aux_phi hφ g a κ hκ

theorem aux_f_out {KH : Subgroup H} {f : H → k} (hf : IsBiInv KH f) (c a : H) :
    f (c * (QuotientGroup.mk a : H ⧸ KH).out) = f (c * a) := by
  obtain ⟨κ, hκ, e⟩ := aux_out (K := KH) a
  rw [e, ← mul_assoc]; exact aux_right hf _ κ hκ

theorem aux_opAt_mul {ι : H →* G} {KH : Subgroup H} (hK : IsCommensurated KH) {f₁ f₂ : H → k}
    (hf₁ : f₁ ∈ Hecke k KH) (hf₂ : f₂ ∈ Hecke k KH) {φ : G → W} (hφ : RightInv (ι '' (KH : Set H)) φ) :
    opAt ι KH f₁ (opAt ι KH f₂ φ) = opAt ι KH (conv KH f₁ f₂) φ := by
  classical
  set A := (aux_fin hK hf₁).toFinset with hA
  set B := (aux_fin hK hf₂).toFinset with hB
  set C := (A ×ˢ B).image (fun p => (QuotientGroup.mk (p.1.out * p.2.out) : H ⧸ KH)) with hC
  have hmemA : ∀ x : H ⧸ KH, f₁ x.out ≠ 0 → x ∈ A := fun x h => by rw [hA, Set.Finite.mem_toFinset]; exact h
  have hmemB : ∀ x : H ⧸ KH, f₂ x.out ≠ 0 → x ∈ B := fun x h => by rw [hB, Set.Finite.mem_toFinset]; exact h
  have hz : ∀ x ∈ A, ∀ z : H ⧸ KH, f₂ (x.out⁻¹ * z.out) ≠ 0 → z ∈ C := by
    intro x hx z hne
    set y : H ⧸ KH := QuotientGroup.mk (x.out⁻¹ * z.out) with hy
    have h1 : f₂ y.out ≠ 0 := by
      have := aux_f_out (KH := KH) hf₂.1 1 (x.out⁻¹ * z.out)
      rw [one_mul, one_mul] at this
      rw [hy, this]; exact hne
    rw [hC, Finset.mem_image]
    refine ⟨(x, y), Finset.mem_product.mpr ⟨hx, hmemB y h1⟩, ?_⟩
    obtain ⟨κ, hκ, e⟩ := aux_out (K := KH) (x.out⁻¹ * z.out)
    show (QuotientGroup.mk (x.out * y.out) : H ⧸ KH) = z
    rw [hy, e]
    have : x.out * (x.out⁻¹ * z.out * κ) = z.out * κ := by group
    rw [this, QuotientGroup.mk_mul_of_mem _ hκ, QuotientGroup.out_eq']
  have inner : ∀ g : G, ∀ x ∈ A, opAt ι KH f₂ φ (g * ι x.out) = ∑ z ∈ C, f₂ (x.out⁻¹ * z.out) • φ (g * ι z.out) := by
    intro g x hx
    let e : H ⧸ KH ≃ H ⧸ KH := MulAction.toPerm x.out
    have h1 : opAt ι KH f₂ φ (g * ι x.out)
        = ∑ᶠ z : H ⧸ KH, f₂ (x.out⁻¹ * z.out) • φ (g * ι z.out) := by
      unfold opAt
      refine finsum_eq_of_bijective e e.bijective (fun y => ?_)
      have ey : e y = QuotientGroup.mk (x.out * y.out) := by
        show x.out • y = _
        conv_lhs => rw [← QuotientGroup.out_eq' y]
        rfl
      rw [ey, aux_f_out hf₂.1, aux_phi_out hφ]
      rw [inv_mul_cancel_left, map_mul, mul_assoc]
    rw [h1]
    refine finsum_eq_sum_of_support_subset _ (fun z hz' => ?_)
    refine hz x hx z (fun h => hz' ?_)
    show f₂ (x.out⁻¹ * z.out) • φ (g * ι z.out) = 0
    rw [h, zero_smul]
  funext g
  have L : opAt ι KH f₁ (opAt ι KH f₂ φ) g = ∑ x ∈ A, f₁ x.out • opAt ι KH f₂ φ (g * ι x.out) := by
    refine finsum_eq_sum_of_support_subset _ (fun x hx => hmemA x (fun h => hx ?_))
    show f₁ x.out • _ = 0
    rw [h, zero_smul]
  have cv : ∀ z : H ⧸ KH, conv KH f₁ f₂ z.out = ∑ x ∈ A, f₁ x.out * f₂ (x.out⁻¹ * z.out) := by
    intro z
    unfold conv
    refine finsum_eq_sum_of_support_subset _ (fun x hx => hmemA x (fun h => hx ?_))
    show f₁ x.out * _ = 0
    rw [h, zero_mul]
  have cvfix : ∀ a : H, ∀ κ ∈ KH, conv KH f₁ f₂ (a * κ) = conv KH f₁ f₂ a := by
    intro a κ hκ
    unfold conv
    refine finsum_congr (fun x => ?_)
    rw [← mul_assoc, aux_right hf₂.1 _ κ hκ]
  have R : opAt ι KH (conv KH f₁ f₂) φ g = ∑ z ∈ C, conv KH f₁ f₂ z.out • φ (g * ι z.out) := by
    refine finsum_eq_sum_of_support_subset _ (fun z hz' => ?_)
    have : conv KH f₁ f₂ z.out ≠ 0 := fun h => hz' (by show conv KH f₁ f₂ z.out • _ = 0; rw [h, zero_smul])
    rw [cv] at this
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact hz x hx z (fun h => hne (by rw [h, mul_zero]))
  rw [L, R]
  have step : ∑ x ∈ A, f₁ x.out • opAt ι KH f₂ φ (g * ι x.out)
      = ∑ x ∈ A, ∑ z ∈ C, (f₁ x.out * f₂ (x.out⁻¹ * z.out)) • φ (g * ι z.out) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [inner g x hx, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun z _ => by rw [mul_smul])
  rw [step, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [cv, Finset.sum_smul]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {G H : Type} [Group G] [Group H] {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
theorem _root_.solution {ι : H →* G} {KH : Subgroup H} {χ : H →* k} (hχ : ∀ κ ∈ KH, χ κ = 1) {α : H}
    {R : Finset H} (hR : IsDCSys KH α R) {φ : G → W} (hφ : RightInv (ι '' (KH : Set H)) φ) (g : G) :
    opAt ι KH (twist χ (dosetInd k KH α)) φ g = χ α • ∑ γ ∈ R, φ (g * ι γ)  := by
  classical
  have hmk : ∀ γ ∈ R, ∃ κ ∈ KH, (QuotientGroup.mk γ : H ⧸ KH).out = γ * κ := fun γ _ => aux_out γ
  have hD : ∀ (a κ : H), κ ∈ KH → a ∈ DoubleCoset.doubleCoset α (KH : Set H) KH →
      a * κ ∈ DoubleCoset.doubleCoset α (KH : Set H) KH := by
    intro a κ hκ ha
    rw [DoubleCoset.mem_doubleCoset] at ha ⊢
    obtain ⟨u, hu, v, hv, e⟩ := ha
    exact ⟨u, hu, v * κ, mul_mem hv hκ, by rw [e]; group⟩
  have hchi : ∀ a ∈ DoubleCoset.doubleCoset α (KH : Set H) KH, χ a = χ α := by
    intro a ha
    rw [DoubleCoset.mem_doubleCoset] at ha
    obtain ⟨u, hu, v, hv, e⟩ := ha
    rw [e, map_mul, map_mul, hχ u hu, hχ v hv, one_mul, mul_one]
  have inj : ∀ a ∈ R, ∀ b ∈ R, (QuotientGroup.mk a : H ⧸ KH) = QuotientGroup.mk b → a = b := by
    intro a ha b hb e
    have h1 : a⁻¹ * b ∈ KH := QuotientGroup.eq.mp e
    obtain ⟨γ, -, huniq⟩ := hR.2 b (hR.1 b hb)
    have e1 := huniq a ⟨ha, h1⟩
    have e2 := huniq b ⟨hb, by rw [inv_mul_cancel]; exact one_mem _⟩
    rw [e1, e2]
  have hsupp : opAt ι KH (twist χ (dosetInd k KH α)) φ g
      = ∑ x ∈ R.image (fun γ => (QuotientGroup.mk γ : H ⧸ KH)),
          (twist χ (dosetInd k KH α)) x.out • φ (g * ι x.out) := by
    refine finsum_eq_sum_of_support_subset _ (fun x hx => ?_)
    have hxD : x.out ∈ DoubleCoset.doubleCoset α (KH : Set H) KH := by
      by_contra hn
      apply hx
      show (twist χ (dosetInd k KH α)) x.out • _ = 0
      unfold twist dosetInd
      rw [Set.indicator_of_notMem hn, mul_zero, zero_smul]
    obtain ⟨γ, ⟨hγ, hm⟩, -⟩ := hR.2 _ hxD
    rw [Finset.coe_image]
    refine ⟨γ, hγ, ?_⟩
    show (QuotientGroup.mk γ : H ⧸ KH) = x
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    exact QuotientGroup.eq.mpr hm
  rw [hsupp, Finset.sum_image inj, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun γ hγ => ?_)
  obtain ⟨κ, hκ, e⟩ := hmk γ hγ
  have hmem : (QuotientGroup.mk γ : H ⧸ KH).out ∈ DoubleCoset.doubleCoset α (KH : Set H) KH := by
    rw [e]; exact hD γ κ hκ (hR.1 γ hγ)
  have hv : (twist χ (dosetInd k KH α)) (QuotientGroup.mk γ : H ⧸ KH).out = χ α := by
    unfold twist dosetInd
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, hchi _ hmem]
  rw [hv, aux_phi_out hφ]

