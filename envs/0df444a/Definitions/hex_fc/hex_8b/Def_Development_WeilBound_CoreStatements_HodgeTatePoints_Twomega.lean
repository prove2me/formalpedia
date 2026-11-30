-- Prove2me | Definitions.hex_fc.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twomega
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_Twomega
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:24:55.939169+00:00
-- url     : https://prove2.me/theorems/fc8baaba-6d55-51ae-bf47-e9e1771a37f4
-- title:
--   Twomega
-- statement:
--   Definitions and structural lemmas for Twomega, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twomega.lean

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_e3.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_mem_augIdeal
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT


set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Twomega
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
section Complete
variable {p : ℕ} {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
end Complete
variable {p : ℕ} {O : Type} [CommRing O] {La : Type} [AddCommGroup La]
  {L : Type} [AddCommGroup L] [Module O L] (X : OrdTower p O La L)
theorem der_smul (n : ℕ) (r : O) (f : LevGrp La p n → O) (w : Module.Dual O L) (h : X.der n f w) :
    X.der n (r • f) (r • w) := by
  have := X.der_mul n _ _ _ _ (X.der_const n r) h
  rw [smul_zero, add_zero] at this
  exact this
theorem der_sub (n : ℕ) (f g : LevGrp La p n → O) (w w' : Module.Dual O L) (h : X.der n f w)
    (h' : X.der n g w') : X.der n (f - g) (w - w') := by
  have := X.der_add n _ _ _ _ h (der_smul X n (-1) g w' h')
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using this
theorem der_of_mem_sq (n : ℕ) (f : X.A n) (hf : f ∈ BT.augIdeal (X.A n) ^ 2) : X.der n f.1 0 := by
  rw [sq] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · obtain ⟨w, hw⟩ := X.der_ex n a.1 a.2
    obtain ⟨w', hw'⟩ := X.der_ex n b.1 b.2
    have ha0 : a.1 1 = 0 := ha
    have hb0 : b.1 1 = 0 := hb
    have := X.der_mul n _ _ _ _ hw hw'
    rw [ha0, hb0, zero_smul, zero_smul, add_zero] at this
    exact this
  · have := X.der_add n _ _ _ _ ha hb
    rw [add_zero] at this
    exact this
variable [Fact p.Prime] {X} {G : PDivGroup p O} {e : ∀ n, G.A n ≃ₐ[O] X.A n} {τ : La →+ G.Tate}
theorem counit_eq (hre : X.Realises G e τ) (n : ℕ) (a : G.A n) :
    Bialgebra.counitAlgHom O (G.A n) a = (e n a).1 1 := by
  have h := hre.pt 0 n a
  rw [map_zero] at h
  exact h
theorem map_ker (hre : X.Realises G e τ) (n : ℕ) :
    (BT.augIdeal (X.A n)).comap (e n) = RingHom.ker (Bialgebra.counitAlgHom O (G.A n)) := by
  ext a
  rw [Ideal.mem_comap, OrderApi.mem_augIdeal, RingHom.mem_ker, counit_eq hre]
theorem mem_sq_iff (hre : X.Realises G e τ) (n : ℕ) (a : G.A n) :
    a ∈ RingHom.ker (Bialgebra.counitAlgHom O (G.A n)) ^ 2 ↔ e n a ∈ BT.augIdeal (X.A n) ^ 2 := by
  have h : (RingHom.ker (Bialgebra.counitAlgHom O (G.A n))).map (e n) = BT.augIdeal (X.A n) := by
    rw [← map_ker hre, Ideal.map_comap_of_surjective _ (e n).surjective]
  rw [← h, ← Ideal.map_pow]
  constructor
  · exact Ideal.mem_map_of_mem _
  · intro h1
    obtain ⟨b, hb, hab⟩ := (Ideal.mem_map_iff_of_surjective _ (e n).surjective).1 h1
    rwa [← (e n).injective hab]
theorem dUnit_eq_zero_iff (hre : X.Realises G e τ) (n : ℕ) (a : G.A n) :
    dUnit O a = 0 ↔ X.der n (e n a).1 0 := by
  rw [dUnit, AugCot.d_eq_zero_iff, mem_sq_iff hre, map_sub, AlgEquiv.commutes]
  set c := Bialgebra.counitAlgHom O (G.A n) a with hc
  have hc' : X.der n (algebraMap O (X.A n) c).1 0 := X.der_const n c
  constructor
  · intro h
    have := X.der_add n _ _ _ _ (der_of_mem_sq X n _ h) hc'
    simpa using this
  · intro h
    have h1 := der_sub X n _ _ _ _ h hc'
    rw [sub_zero] at h1
    refine X.der_zero n ⟨e n a - algebraMap O (X.A n) c, ?_⟩ h1
    rw [OrderApi.mem_augIdeal, hc, counit_eq hre]
    exact sub_self _
theorem dUnit_eq_iff (hre : X.Realises G e τ) (n : ℕ) (a b : G.A n) (w : Module.Dual O L)
    (h : X.der n (e n a).1 w) : dUnit O b = dUnit O a ↔ X.der n (e n b).1 w := by
  rw [← sub_eq_zero, dUnit, dUnit, ← map_sub]
  refine (dUnit_eq_zero_iff hre n (b - a)).trans ?_
  rw [map_sub]
  constructor
  · intro h1
    have := X.der_add n _ _ _ _ h1 h
    simpa using this
  · intro h1
    have := der_sub X n _ _ _ _ h1 h
    rw [sub_self] at this
    exact this
omit [Fact p.Prime] in
theorem exists_der (e : ∀ n, G.A n ≃ₐ[O] X.A n) (n : ℕ) (w : Module.Dual O L) :
    ∃ a : G.A n, X.der n (e n a).1 w := by
  obtain ⟨f, hf, h⟩ := X.der_onto n w
  exact ⟨(e n).symm ⟨f, hf⟩, by rwa [AlgEquiv.apply_symm_apply]⟩
def cls (e : ∀ n, G.A n ≃ₐ[O] X.A n) (n : ℕ) (w : Module.Dual O L) : Cot O (G.A n) :=
  dUnit O (exists_der e n w).choose
theorem dUnit_eq_cls (hre : X.Realises G e τ) (n : ℕ) (a : G.A n) (w : Module.Dual O L) :
    dUnit O a = cls e n w ↔ X.der n (e n a).1 w :=
  dUnit_eq_iff hre n _ a w (exists_der e n w).choose_spec
theorem der_res (hre : X.Realises G e τ) (n : ℕ) (a : G.A (n + 1)) (w : Module.Dual O L)
    (h : X.der (n + 1) (e (n + 1) a).1 w) : X.der n (e n (G.res n a)).1 w :=
  X.der_res n _ _ w h (hre.res n a)
def toOmega (hre : X.Realises G e τ) : Module.Dual O L →ₗ[O] G.omega where
  toFun w := ⟨fun n => cls e n w, fun n => by
    obtain ⟨a, ha⟩ := exists_der e (n + 1) w
    change cotMap (G.res n) (cls e (n + 1) w) = cls e n w
    rw [← (dUnit_eq_cls hre _ a w).2 ha, cotMap_d, dUnit_eq_cls hre]
    exact der_res hre n a w ha⟩
  map_add' w w' := Subtype.ext (funext fun n => by
    obtain ⟨a, ha⟩ := exists_der e n w
    obtain ⟨b, hb⟩ := exists_der e n w'
    change cls e n (w + w') = cls e n w + cls e n w'
    rw [← (dUnit_eq_cls hre _ a w).2 ha, ← (dUnit_eq_cls hre _ b w').2 hb, dUnit, dUnit, ← map_add, eq_comm]
    refine (dUnit_eq_cls hre _ _ _).2 ?_
    rw [map_add]
    exact X.der_add n _ _ _ _ ha hb)
  map_smul' r w := Subtype.ext (funext fun n => by
    obtain ⟨a, ha⟩ := exists_der e n w
    change cls e n (r • w) = r • cls e n w
    rw [← (dUnit_eq_cls hre _ a w).2 ha, dUnit, ← map_smul, eq_comm]
    refine (dUnit_eq_cls hre _ _ _).2 ?_
    rw [map_smul]
    exact der_smul X n r _ _ ha)
end PositivityTheory.HtPt.Twomega
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi


