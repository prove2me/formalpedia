-- Prove2me | solution 1 for GlobalTheory.T.level_coefficient_compatibility
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:37:11.595696+00:00
-- url     : https://prove2.me/submissions/33fdd384-77b6-49ae-9b53-0225b8d982dc

import Mathlib
import Definitions.hex_dc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCoefficientCompatibility
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCoefficientCompatibilityStatement
import Theorems.hex_80.hex_58.Thm_Formalism_IndefR_Lev_lift_div_mem
import Theorems.hex_79.hex_73.Thm_GlobalTheory_CoverHalf_eq_prod_of_squarefree
import Theorems.hex_a7.hex_40.Thm_GlobalTheory_CoverHalf_prod_map_le_iff
import Theorems.hex_45.hex_8a.Thm_GlobalTheory_CoverHalf_squarefree_span_g
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_Frames_frMap_unique_refl_iff
import Theorems.hex_53.hex_71.Thm_GlobalTheory_LevSplit_swp_bij
import Theorems.hex_20.hex_d3.Thm_GlobalTheory_LevelActAnyField_comb_gen
import Theorems.hex_71.hex_98.Thm_GlobalTheory_LevelActAnyField_cong_of_red
import Theorems.hex_b3.hex_f8.Thm_GlobalTheory_LevelActAnyField_eq_one_of_full_upper_block_eq_one
import Theorems.hex_79.hex_88.Thm_GlobalTheory_LevelActAnyField_exists_div_lat
import Theorems.hex_12.hex_0c.Thm_GlobalTheory_LevelActAnyField_exists_move_of_sim
import Theorems.hex_1a.hex_77.Thm_GlobalTheory_LevelActAnyField_finVec_sub
import Theorems.hex_cb.hex_e2.Thm_GlobalTheory_LevelActAnyField_latEmb_cast
import Theorems.hex_00.hex_46.Thm_GlobalTheory_LevelActAnyField_mem_latHat_frame
import Theorems.hex_8d.hex_73.Thm_GlobalTheory_LevelActAnyField_mem_of_half
import Theorems.hex_eb.hex_e4.Thm_GlobalTheory_LevelActAnyField_stab_of_St
import Theorems.hex_59.hex_6a.Thm_GlobalTheory_LevelActAnyField_transfer_gen
import Theorems.hex_d7.hex_27.Thm_GlobalTheory_LevelActionLaws_eta_congr
import Theorems.hex_ca.hex_b6.Thm_GlobalTheory_Member_AALev_congruences_agree
import Theorems.hex_77.hex_2e.Thm_GlobalTheory_MoveCalc_frMove_calculus
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_exists_sim_of_aut_mod
import Theorems.hex_33.hex_6a.Thm_GlobalTheory_exists_unique_frMove
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_bf.hex_d4.Thm_P2M_GlobalTheory_LevelActAnyField_frMove_transfer__b2183f095f0a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Collected
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
end Collected
end Formalism.IndefR.FWT
end
end
section
noncomputable section
namespace GlobalTheory.LevelActAnyField
section Moduli
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelActionLaws
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H}
  {l : Level H}
theorem actLaws_of_action_mod (hpq : 1 ≤ D.p + D.q) (hA : l.A.Coprime l.M) (Xo : Moduli D l) (c : Coeff l)
    {G : Type} [Group G] (lev : G → D.La →ₗ[𝓞 E] D.La)
    (h1 : ∀ a, lev 1 a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La))
    (hm : ∀ g g' a, lev (g * g') a - lev g (lev g' a) ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) :
    ActLaws (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (fun t y y' => FrBor t y y')
      (fun {S : Type} [CommRing S] [Algebra c.F S] (g' : G) (y y' : FrPt Xo c S) =>
        levActR (Xo := Xo) (c := c) (fun g => (lev g, LinearMap.id)) g' y y') := by
  have hs : ∀ g : G, ∃ s : Sim D, (∀ a, s.f l.M a - lev g a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) ∧
      (∀ a, D.ModN l.A (s.f l.A a - a)) ∧ (l.A : ℤ) ∣ s.ν l.A - 1 := fun g => by
    refine GlobalTheory.exists_sim_of_aut_mod E H D l l.A (lev g) hpq l.A_pos hA fun x hx => ?_
    have a1 : lev g⁻¹ (lev g x) ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
      have := Submodule.mem_map_of_mem (f := lev g⁻¹) hx
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    have a2 := hm g⁻¹ g x
    rw [inv_mul_cancel] at a2
    have e : x = (lev 1 x - lev g⁻¹ (lev g x)) + lev g⁻¹ (lev g x) - (lev 1 x - x) := by abel
    rw [e]
    exact sub_mem (add_mem a2 a1) (h1 x)
  obtain ⟨⟨ι, hι, hone⟩, hmul, hnb⟩ := GlobalTheory.MoveCalc.frMove_calculus E H D l Xo c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g S _ _ y
    obtain ⟨ρ, ν, i, h⟩ := exists_move_of_sim hpq Xo _ (hs g)
    obtain ⟨y', hy'⟩ := (GlobalTheory.exists_unique_frMove E H D l Xo c ρ ν h.1 S y).1
    exact ⟨y', ρ, ν, i, h, hy'⟩
  · intro g S _ _ y y' y'' h' h''
    obtain ⟨ρ, ν, i, h, hm⟩ := h'
    have hm' := frMove_transfer' hpq Xo c _ (hs g) i h h''
    obtain rfl := (GlobalTheory.exists_unique_frMove E H D l Xo c ρ ν h.1 S y).2 y' y'' ν rfl hm hm'
    exact (GlobalTheory.Frames.frMap_unique_refl_iff E H D l Xo c S S (AlgHom.id c.F S) y').2.1
  · intro S _ _ y
    refine ⟨𝟙 _, ι, inferInstance, ⟨Category.id_comp _, fun a => ?_, fun a => ?_⟩, hone S y⟩
    · rw [hι, Category.comp_id, Category.id_comp]
      exact congrArg _ (eta_congr Xo (h1 a))
    · rw [hι, Category.comp_id, Category.id_comp]
      rfl
  · intro g g' S _ _ y y' y'' h h'
    obtain ⟨ρ, ν, i, h, hv⟩ := h
    obtain ⟨ρ', ν', i', h', hv'⟩ := h'
    obtain ⟨μ, hμ, hc⟩ := hmul ρ ρ' ν ν'
    refine ⟨ρ ≫ ρ', μ, inferInstance, ⟨?_, fun a => ?_, fun a => ?_⟩, hc S y y' y'' hv hv'⟩
    · rw [Category.assoc, h'.1, h.1]
    · have e : Xo.univ.eta (lev (g * g') a) = Xo.univ.eta (lev g (lev g' a)) := eta_congr Xo (hm g g' a)
      have b1 : (Xo.univ.eta (lev g (lev g' a))).left ≫ ν.φ = ρ ≫ (Xo.univ.eta (lev g' a)).left := h.2.1 _
      have b2 : (Xo.univ.eta (lev g' a)).left ≫ ν'.φ = ρ' ≫ (Xo.univ.eta a).left := h'.2.1 _
      show (Xo.univ.eta (lev (g * g') a)).left ≫ μ.φ = _
      rw [e, hμ, ← Category.assoc, b1, Category.assoc, b2, Category.assoc]
    · have b1 : (Xo.univ.etaA a).left ≫ ν.φ = ρ ≫ (Xo.univ.etaA a).left := h.2.2 _
      have b2 : (Xo.univ.etaA a).left ≫ ν'.φ = ρ' ≫ (Xo.univ.etaA a).left := h'.2.2 _
      show (Xo.univ.etaA a).left ≫ μ.φ = _
      rw [hμ, ← Category.assoc, b1, Category.assoc, b2, Category.assoc]
  · intro g S T _ _ _ _ φ y y' z z' hyz hy hz
    obtain ⟨ρ, ν, i, h, hm⟩ := hy
    exact (hnb ρ ν).1 S T φ y y' z z' hyz hm (frMove_transfer' hpq Xo c _ (hs g) i h hz)
  · intro g S _ _ t y y' z z' hyz hy hz
    obtain ⟨ρ, ν, i, h, hm⟩ := hy
    exact (hnb ρ ν).2 S t y y' z z' hyz hm (frMove_transfer' hpq Xo c _ (hs g) i h hz)
end Moduli
end GlobalTheory.LevelActAnyField
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Red
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Red
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace GlobalTheory.LevelActAnyField
section Adelic
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV
  Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.Pj GlobalTheory.Member GlobalTheory.LevSplit
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem cong_of_princ {V : HSp D} {β : GL (Fin V.rank) (EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (h : IsSDFrame V β Λ 1) (Pg : Finset (Pl D.host.E))
    {J : Ideal (𝓞 D.host.E)} {M : ℕ} (hIJ : (∏ PP ∈ Pg, PP.asIdeal) * J = Ideal.span {(M : 𝓞 D.host.E)})
    {k : GA D V} (hk : finE V k ∈ St β) (hx : ∀ PP ∈ Pg, redFn β PP (finE V k) = 1) :
    ∀ a ∈ J • latG V 1, ∃ w ∈ latGHat V 1, (finHom V k).1 *ᵥ finVec V a - finVec V a = M • w := by
  refine ((AALev.congruences_agree D V k).2 M J).1 fun b hb z hz => ?_
  rw [mem_latHat_frame h] at hz
  obtain ⟨y, hy, e⟩ := cong_of_red β Λ h.choose_spec.1 Pg hIJ _ hk hx hb hz
  choose y' hy' using fun i => (swp_bij (F := D.host.F) (E := D.host.E)).2 (y i)
  have hy2 : y' ∈ latHat V := (mem_latHat_frame h _).2 (by rw [funext hy']; exact hy)
  exact ⟨y', hy2, transfer_gen (swp D.host.F D.host.E) swp_bij.1 (finHom V k).1
    ((1 : Af D.host.F) ⊗ₜ (b : D.host.E)) z y' y hy' M e⟩
end Adelic
end GlobalTheory.LevelActAnyField
end
end
section
noncomputable section
namespace GlobalTheory.LevelActAnyField
section Adelic
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV
  Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.Pj GlobalTheory.Member GlobalTheory.LevSplit
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem mul_on_half {V : HSp D} {β : GL (Fin V.rank) (EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (h : IsSDFrame V β Λ 1)
    (L : LevDat D.host.E ℂ V.rank) (hL : V.rank = L.r)
    {J : Ideal (𝓞 D.host.E)} {M : ℕ} (hIJ : (∏ PP ∈ L.Pg, PP.asIdeal) * J = Ideal.span {(M : 𝓞 D.host.E)})
    (hM : M ≠ 0) {La : Type} [AddCommGroup La] [Module (𝓞 D.host.E) La]
    {ι : La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)} (hι : LatEmb V ι) {G : Type} [Group G] (eG : G →* G0 L.Pg L.r)
    (lev : G → La →ₗ[𝓞 D.host.E] La)
    (hlev : ∀ g, ∃ κ, IsLevelLift V β L (eG g) κ ∧
      ∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ∃ w ∈ latGHat V 1,
        finVec V (ι (lev g a)) - (finHom V κ).1.mulVec (finVec V (ι a)) = M • w) :
    (∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ∃ b, lev 1 a - a = M • b) ∧
      ∀ g g', ∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ∃ b, lev (g * g') a - lev g (lev g' a) = M • b := by
  choose κ hκ hk using hlev
  have hmem : ∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ι a ∈ J • latG V 1 := fun a ha => by
    have := Submodule.mem_map_of_mem (f := ι) ha
    rwa [Submodule.map_smul'', Submodule.map_top, hι.2] at this
  have triv : ∀ k : GA D V, finE V k ∈ parLev D.sp.cm V.gram β L → rTup β L (finE V k) = 1 →
      ∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ∃ w ∈ latGHat V 1,
        (finHom V k).1 *ᵥ finVec V (ι a) - finVec V (ι a) = M • w := fun k h1 h2 a ha =>
    cong_of_princ h L.Pg hIJ (parLev_St h1) (fun PP hP => eq_one_of_full_upper_block_eq_one L.hr hL (congrFun h2 ⟨PP, hP⟩)) _ (hmem a ha)
  refine ⟨fun a ha => ?_, fun g g' a ha => ?_⟩
  · obtain ⟨w, hw, e⟩ := hk 1 a ha
    obtain ⟨w', hw', e'⟩ := triv (κ 1) (hκ 1).2.1 ((hκ 1).2.2.trans (map_one eG)) a ha
    refine exists_div_lat hι hM (add_mem hw hw') ?_
    rw [map_sub, finVec_sub, smul_add, ← e, ← e', sub_add_sub_cancel]
  · have ha' : lev g' a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La) := by
      have := Submodule.mem_map_of_mem (f := lev g') ha
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    have hp : finE V (κ g * κ g') ∈ parLev D.sp.cm V.gram β L := by
      rw [map_mul]; exact mul_mem (hκ g).2.1 (hκ g').2.1
    have hl : IsLevelLift V β L (eG (g * g')) (κ g * κ g') :=
      ⟨mul_mem (hκ g).1 (hκ g').1, hp, by
        rw [map_mul, rTup_mul (hκ g).2.1 (hκ g').2.1, (hκ g).2.2, (hκ g').2.2, map_mul]⟩
    have hd := lift_div_mem hl (hκ (g * g'))
    obtain ⟨w₁, hw₁, e₁⟩ := hk (g * g') a ha
    obtain ⟨w₂, hw₂, e₂⟩ := hk g _ ha'
    obtain ⟨w₃, hw₃, e₃⟩ := hk g' a ha
    obtain ⟨w₄, hw₄, e₄⟩ := triv _ hd.2.1 hd.2.2 a ha
    have hU : (finHom V (κ g)).1 * (finHom V (κ g')).1 * (finHom V ((κ g * κ g')⁻¹ * κ (g * g'))).1 =
        (finHom V (κ (g * g'))).1 := by
      refine congrArg Units.val (a₁ := finHom V (κ g) * finHom V (κ g') * finHom V ((κ g * κ g')⁻¹ * κ (g * g'))) ?_
      rw [← (finHom V).map_mul, ← (finHom V).map_mul, mul_inv_cancel_left]
    have hw₅ := stab_of_St h (parLev_St hp) _ hw₄
    have hK : (finHom V (κ g * κ g')).1 = (finHom V (κ g)).1 * (finHom V (κ g')).1 :=
      congrArg Units.val ((finHom V).map_mul _ _)
    rw [hK] at hw₅
    refine exists_div_lat hι hM (sub_mem (sub_mem (add_mem hw₁ hw₅) hw₂)
      (stab_of_St h (parLev_St (hκ g).2.1) _ hw₃)) ?_
    exact ((congrArg (finVec V) (ι.map_sub _ _)).trans (finVec_sub V _ _)).trans
      (comb_gen _ _ _ _ hU M _ _ _ _ _ _ _ _ e₁ e₂ e₃ e₄)
end Adelic
end GlobalTheory.LevelActAnyField
end
end
section
noncomputable section
namespace GlobalTheory.LevelActAnyField
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem actLev_of_levIs : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec), R.Char F → Nonempty (FWTie T R κ v₀) → T.pb = R.C.P.pb → ∀ (i : Fin D.R.m) (c' : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff T.Q.l) (lev : G → (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La), LevIs R i (iotaW T i) T.Q.l.M (Mfr T.Q.l) lev → ActLev (Xo := T.Q.Xo ((i : ℕ) + 1)) c' (fun g => (lev g, (LinearMap.id : (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La))) := by
  intro D G _ _ Pl0 T0 A T _ R F κ v₀ hC ⟨t⟩ hO i c' lev hlev
  have hT := t.laws
  have hj : InR D ((i : ℕ) + 1) := ⟨Nat.le_add_left _ _, i.2⟩
  have hpq : 1 ≤ (T.Q.Dw ((i : ℕ) + 1)).p + (T.Q.Dw ((i : ℕ) + 1)).q := by
    have h1 := (hT.pins.2.2.2 _ hj).1
    have h2 := D.R.m_add_three_le_k
    rw [h1]
    simp only [Ranks.sigW]
    omega
  have hA : T.Q.l.A.Coprime T.Q.l.M := by rw [hT.pins.2.1.2]; exact Nat.coprime_one_left _
  have hprod := T.Q.l.prod
  have hMb : T.Q.l.Mb = ∏ PP ∈ R.Pg, PP.asIdeal := by
    refine GlobalTheory.CoverHalf.eq_prod_of_squarefree ?_ _ fun PP => ?_
    · rw [hT.pins.2.1.1] at hprod
      exact (hprod ▸ GlobalTheory.CoverHalf.squarefree_span_g D : Squarefree (T.Q.l.Mb * _)).of_mul_left
    · rw [hC.lev.Pg, hT.half.2, GlobalTheory.CoverHalf.prod_map_le_iff, hO]
      rfl
  have hι : LatEmb (Wc D i) (iotaW T i) := by
    obtain ⟨hr, _, _, _, _, _, _, h, _⟩ := hT.adPin _ hj _ T.good_σ₀
    exact latEmb_cast (hT.spaceW _ hj _ T.good_σ₀) hr (rank_Wc i) _ h
  have hM : T.Q.l.M ≠ 0 := by have := T.Q.l.three_le; omega
  obtain ⟨h1, hm⟩ := mul_on_half (hC.lev.βW i) (R.datWp i R.triv) (rank_Wc i) (J := Mfr T.Q.l)
    (hMb ▸ hprod) hM hι R.eG.toMonoidHom lev hlev
  exact actLaws_of_action_mod hpq hA _ c' lev (mem_of_half (lev 1 - LinearMap.id) h1)
    fun g g' => mem_of_half (lev (g * g') - lev g ∘ₗ lev g') (hm g g')
end GlobalTheory.LevelActAnyField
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec), R.Char F → Nonempty (FWTie T R κ v₀) → T.pb = R.C.P.pb → ∀ (i : Fin D.R.m) (c' : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff T.Q.l) (lev : G → (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La), LevIs R i (iotaW T i) T.Q.l.M (Mfr T.Q.l) lev → ActLev (Xo := T.Q.Xo ((i : ℕ) + 1)) c' (fun g => (lev g, (LinearMap.id : (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La))) := by
  first | exact @GlobalTheory.LevelActAnyField.actLev_of_levIs | exact GlobalTheory.LevelActAnyField.actLev_of_levIs | (intros; apply GlobalTheory.LevelActAnyField.actLev_of_levIs <;> assumption)
