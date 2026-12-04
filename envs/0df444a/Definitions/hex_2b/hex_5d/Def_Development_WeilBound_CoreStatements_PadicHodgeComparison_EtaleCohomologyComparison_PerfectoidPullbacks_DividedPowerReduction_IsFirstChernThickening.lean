-- Prove2me | Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:33:04.547646+00:00
-- url     : https://prove2.me/theorems/2b5dc12e-91df-5c5f-9c90-b8e4715361bd
-- title:
--   Is First Chern Thickening
-- statement:
--   Definitions and structural lemmas for Is First Chern Thickening, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/DividedPowerReduction/IsFirstChernThickening.lean

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_af.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_JEqPdPow
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb
section Cup
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
def sqP (b : IdF A) : CH.Pairing (sq (IdF.top A) b) (sq (IdF.top A) b) (sq (IdF.top A) b) where
  μ T := LinearMap.mk₂ R (fun (x y : sqM (IdF.top A) b T) => (⟨x.1 * y.1, Ideal.mul_mem_left _ _ y.2⟩ : sqM (IdF.top A) b T))
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))
  nat φ x y := Subtype.ext (map_mul (Ideal.quotientMapₐ _ (A.map φ).hom fun _ hx => b.map_mem φ hx) _ _).symm
end Cup
section Some
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
def toSome (r : ℤ) (c : b.R) (j : ℕ) : HM Q none c j →ₗ[b.R] HM Q (some r) c j :=
  (sqLe (a := IdF.top _) (a' := IdF.top _) (b := stdI Q none c) (b' := stdI Q (some r) c) (fun _ => le_rfl)
    fun _ => sup_le_sup_right bot_le _).pull j
end Some
section C1
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
def IsFirstChernThickening (Q : ObjectProperty (Thick (nlFun γ p X q κ))) (D : E.LineData X) (N : ℕ) (z : HO Q 2) : Prop :=
  ∀ (C : Type 1) [Category.{0} C] (G : C ⥤ Q.FullSubcategory), (∀ T, ∃ V ∈ 𝒱D D, InU V (G.obj T).obj) →
    ∀ Λ : B.CLift (q := q) (b := nlBase R I γ p) (ht := rfl) (κ := κ) (G ⋙ Q.ι) D,
      ∃ hz : CH.d (G ⋙ CH.modF (sP Q).A) 2 (Λ.coc (RingHom.id R) N) = 0,
        (CH.cx (G ⋙ CH.modF (sP Q).A)).cls _ hz = (CH.Mor.restrict (CH.modF (sP Q).A) G).pull 2 z
end C1
section NM
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [CommRing A'] [Algebra O A] [Algebra O A'] {I : Ideal A} {I' : Ideal A'}
  {γ : DividedPowers I} {γ' : DividedPowers I'} {X X' : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {q' : X' ⟶ Spec (CommRingCat.of O)}
  {σ : A →+* A'} (m : NMor γ q (κA O I) γ' q' (κA O I') σ) (l s : ℕ)
theorem nm_mem (T : Thick (nlFun γ' 0 X' q' (κA O I'))) (h : TS γ' q' l s {⊤} T) : TS γ q l s {⊤} ((m.mor 0).obj T) :=
  ⟨h.1, ⊤, rfl, fun _ _ => trivial⟩
def nmS : SMor (sP (TS γ q l s {⊤})) (sP (TS γ' q' l s {⊤})) σ := m.smor _ _ (nm_mem m l s)
theorem nm_std (r : Option ℤ) (n : ℕ) : (nmS m l s).Le (stdI _ r ((l : A) ^ n)) (stdI _ r ((l : A') ^ n)) := by
  intro T x hx
  have e : (T.obj.i.comp σ) ((l : A) ^ n) = T.obj.i ((l : A') ^ n) := by rw [map_pow, map_pow, map_natCast, map_natCast]
  cases r
  · change x ∈ (⊥ : Ideal T.obj.B) ⊔ Ideal.span {(T.obj.i.comp σ) ((l : A) ^ n)} at hx
    rw [e] at hx; exact hx
  · change x ∈ (T.obj.pdPow _ : Ideal T.obj.B) ⊔ Ideal.span {(T.obj.i.comp σ) ((l : A) ^ n)} at hx
    rw [e] at hx; exact hx
def nmHM (r : Option ℤ) (n j : ℕ) : HM (TS γ q l s {⊤}) r ((l : A) ^ n) j →ₛₗ[σ] HM (TS γ' q' l s {⊤}) r ((l : A') ^ n) j :=
  ((nmS m l s).sq (a := IdF.top _) (a' := IdF.top _) (fun _ _ _ => trivial) (nm_std m l s r n)).pull j
def nmHO (j : ℕ) : HO (TS γ q l s {⊤}) j →ₛₗ[σ] HO (TS γ' q' l s {⊤}) j := (nmS m l s).o.pull j
end NM
end CrystallineSemistableComparison.Pb


