-- Prove2me | solution 1 for UpperTheory.V.W.exists_character_lifting_psi_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:59:25.919762+00:00
-- url     : https://prove2.me/submissions/22960132-d109-43c8-9124-31419635c168

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_17.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamZl
import Definitions.hex_b0.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFactor
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_ec.hex_05.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfOpenSet
import Definitions.hex_0f.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFree
import Theorems.hex_2f.hex_ea.Thm_UpperTheory_V_W_psib_mu
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_e6.hex_32.Thm_UpperTheory_Reformulated_B_LocallyConstantOfOpenSet_lc_of_open
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
private theorem teich_ex (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) l] :
    ∃ τ : ResidueField O →* O, ∀ x, residue O (τ x) = x := by
  haveI : CharP (O ⧸ maximalIdeal O) l := inferInstanceAs (CharP (ResidueField O) l)
  haveI : PerfectRing (ResidueField O) l := inferInstance
  let j : ResidueField O →+* Perfection (O ⧸ maximalIdeal O) l :=
    Perfection.lift l (ResidueField O) (O ⧸ maximalIdeal O) (RingHom.id (ResidueField O))
  have hj : ∀ x, Perfection.coeff (O ⧸ maximalIdeal O) l 0 (j x) = x := fun x => by
    have := (Perfection.lift l (ResidueField O) (O ⧸ maximalIdeal O)).symm_apply_apply (RingHom.id (ResidueField O))
    exact RingHom.congr_fun this x
  refine ⟨(Perfection.teichmuller l (maximalIdeal O)).comp j, fun x => ?_⟩
  exact (Perfection.mk_teichmuller (j x)).trans (hj x)
private theorem lc_of_open {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    (f : G →* H) (h : IsOpen (f.ker : Set G)) : IsLocallyConstant f :=
  _root_.UpperTheory.Reformulated.B.LocallyConstantOfOpenSet.lc_of_open f h
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
namespace UpperTheory.V.W
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[l] O] [Finite (ResidueField O)] [CharP (ResidueField O) l] (n : ℕ) (r : Resid F O n) (d : F.Vl → ℕ) (A : ∀ v, LocAb l (F.Gv v) (F.Iv v) (d v)), ∀ v i, ∃ ψ : F.Gv v →* Oˣ, r.IsPsi v i ψ := by
  intro l _ F O _ _ _ _ _ _ _ n r d A v i
  obtain ⟨τ, hτ⟩ := teich_ex l O
  let P := CommGroup.primaryComponent (TopologicalAbelianization (F.Gv v)) l
  let q : F.mu v →* P := ((QuotientGroup.mk' _).comp (F.mu v).subtype).codRestrict P fun g => g.2
  have hq : Function.Surjective q := by
    rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact ⟨⟨g, hx⟩, rfl⟩
  have hker : q.ker ≤ (r.th v i).ker := fun g hg => by
    have h1 : (q g : TopologicalAbelianization (F.Gv v)) = 1 := by rw [MonoidHom.mem_ker.1 hg]; rfl
    exact r.th_comm v i g ((QuotientGroup.eq_one_iff _).1 h1)
  let t : P →* Oˣ := q.liftOfSurjective hq ⟨r.th v i, hker⟩
  have ht : ∀ g, t (q g) = r.th v i g := fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  have hres : ∀ x : P, residue O (t x) = 1 := fun x => by
    obtain ⟨k, hk⟩ := (CommGroup.primaryComponent.isPGroup (G := TopologicalAbelianization (F.Gv v)) (p := l)) x
    have h1 : residue O (t x) ^ l ^ k = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hk]; simp
    have h2 : (residue O (t x) - 1) ^ l ^ k = 0 := by rw [sub_pow_char_pow, h1]; simp
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero k (Fact.out : l.Prime).ne_zero) |>.1 h2)
  have hb : ∀ g : F.mu v, (A v).b g = q g := fun g => Subtype.ext ((A v).b_mu g g.2)
  have hrO : ∀ x : O, res O O x = residue O x := fun x => (res O O).commutes x
  refine ⟨(Units.map τ).comp (r.psib v i) * t.comp (A v).b, fun N => ?_, fun g => ?_, fun g => ?_⟩
  · exact ((lc_of_open _ (r.psib_open v i)).prodMk (lc_of_open _ (A v).b_open)).comp
      fun p => Ideal.Quotient.mk (maximalIdeal O ^ N) ((Units.map τ p.1 * t p.2 : Oˣ) : O)
  · rw [hrO]
    show residue O (τ (r.psib v i g) * t ((A v).b g)) = _
    rw [map_mul, hτ, hres, mul_one]
  · show τ (r.psib v i g) * t ((A v).b g) = (r.th v i g : O)
    have h1 : ((r.psib v i g : (ResidueField O)ˣ) : ResidueField O) = 1 := by
      exact congrArg Units.val (psib_mu l F O n r v i g)
    rw [h1, map_one, one_mul, hb, ht]
end UpperTheory.V.W
