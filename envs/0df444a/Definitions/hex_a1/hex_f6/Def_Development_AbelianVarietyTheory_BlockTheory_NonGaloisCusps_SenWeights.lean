-- Prove2me | Definitions.hex_a1.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SenWeights
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SenWeights
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:32:10.132497+00:00
-- url     : https://prove2.me/theorems/a1f682da-47f8-504e-bb4c-8046020925e2
-- title:
--   Sen Weights
-- statement:
--   Definitions and structural lemmas for Sen Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SenWeights.lean

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.SenWeightsAlt
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc TensorProduct
def cA (F : Type) [Field F] [CharZero F] (l : ℕ) [Fact l.Prime] (a : ℤ) : F :=
  ((1 + (l : F)) ^ a - 1) / (-(l : F))
example (l : ℕ) [Fact l.Prime] : cA ℚ_[l] l 0 = 0 := by simp [cA]
example (l : ℕ) [Fact l.Prime] : cA ℚ_[l] l 1 = -1 := by
  have h : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  simp only [cA, zpow_one, add_sub_cancel_left]
  field_simp
def cMulti (F : Type) [Field F] [CharZero F] (l : ℕ) [Fact l.Prime] (U : Multiset ℤ) (j j' : ℤ) : Multiset F :=
  U.bind fun u => (Finset.Ico j j').val.map fun j'' => cA F l (j'' - u)
section Operators
variable {O A D : Type} [CommRing O] [CommRing A] [Algebra O A] [AddCommGroup D] [Module A D] [Module O D]
  [IsScalarTower O A D]
def mulBy (O : Type) [CommRing O] [Algebra O A] (D : Type) [AddCommGroup D] [Module A D] [Module O D]
    [IsScalarTower O A D] (a : A) : D →ₗ[O] D :=
  (a • (LinearMap.id : D →ₗ[A] D)).restrictScalars O
def qpow (q : A) (j : ℤ) (P : Submodule O D) : Submodule O D :=
  (P.map (mulBy O D (q ^ j.toNat))).comap (mulBy O D (q ^ (-j).toNat))
example (q : A) (P : Submodule O D) : qpow q 0 P = P := by
  ext x
  simp [qpow, mulBy]
example (q : A) (P : Submodule O D) (x : D) : x ∈ qpow q (-1) P ↔ q • x ∈ P := by
  simp [qpow, mulBy]
abbrev Quo (P Q : Submodule O D) : Type := ↥P ⧸ Q.submoduleOf P
def IsNab (π : A) (g : D →ₗ[O] D) (P Q : Submodule O D) (f : Module.End O (Quo P Q)) : Prop :=
  (∀ x : ↥P, ∃ y : ↥P, π • (y : D) = g x - x) ∧
    ∀ x y : ↥P, π • (y : D) = g x - x → f (Submodule.Quotient.mk x) = Submodule.Quotient.mk y
def DiagWith {F V : Type} [Field F] [AddCommGroup V] [Module F V] (f : Module.End F V) (S : Multiset F) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m) F V) (e : Fin m → F),
    (∀ a, f (b a) = e a • b a) ∧ (Finset.univ : Finset (Fin m)).val.map e = S
def CharWith {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] (f : Module.End k V) (S : Multiset k) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m) k V),
    (LinearMap.toMatrix b b f).charpoly = (S.map fun x => Polynomial.X - Polynomial.C x).prod
def Graded (F : Type) [Field F] [CharZero F] [Algebra O F] (l : ℕ) [Fact l.Prime] (π q : A) (g : D →ₗ[O] D)
    (P : Submodule O D) (d : ℕ) (U : Multiset ℤ) : Prop :=
  ∀ j j' : ℤ, j < j' →
    Nonempty (Module.Basis (Fin ((j' - j).toNat * d)) O (Quo (qpow q j P) (qpow q j' P))) ∧
      ∃ f : Module.End O (Quo (qpow q j P) (qpow q j' P)),
        IsNab π g (qpow q j P) (qpow q j' P) f ∧ DiagWith (f.baseChange F) (cMulti F l U j j')
def redSub (lam : O) (π : A) (P : Submodule O D) : Submodule O D :=
  P.map (lam • (LinearMap.id : D →ₗ[O] D)) ⊔ P.map (mulBy O D π)
def SenIs (lam : O) (π : A) (g : D →ₗ[O] D) (P : Submodule O D) (U : Multiset ℤ) : Prop :=
  ∃ f : Module.End O (Quo P (redSub lam π P)), IsNab π g P (redSub lam π P) f ∧
    CharWith (f.baseChange (O ⧸ Ideal.span {lam})) (U.map fun u => (u : O ⧸ Ideal.span {lam}))
end Operators
section Wach
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
def qq : LetA O n := W.π₀ + ((PD.p : ℕ) : LetA O n)
def Ni (T : LocLat G Qp LL O) (i : ZMod n) : Submodule O (W.DD T) :=
  W.NΔ T ⊓ (W.Nl T i).restrictScalars O
def IsInvMult (g : W.Gam) (T₁ : LocLat G Qp LL O) (i : ZMod n) (e : W.DD T₁) (b : LetA O n) : Prop :=
  (∀ x, x ∈ Ni W T₁ i ↔ ∃ a ∈ W.AΔ, x = a • e) ∧ (∀ a ∈ W.AΔ, a • e = 0 → a i = 0) ∧
    b ∈ W.AΔ ∧ b • W.γD T₁ g e = e
def twγ (g : W.Gam) (T : LocLat G Qp LL O) (b : LetA O n) : W.DD T →ₗ[O] W.DD T :=
  mulBy O (W.DD T) b ∘ₗ W.γD T g
def Concl [CharZero LL] (l : ℕ) [Fact l.Prime] (lam : O) (T : LocLat G Qp LL O) (i : ZMod n)
    (g' : W.DD T →ₗ[O] W.DD T) (U : Multiset ℤ) : Prop :=
  Graded LL l W.π₀ (qq W) g' (Ni W T i) (Module.finrank LL T.V) U ∧ SenIs lam W.π₀ g' (Ni W T i) U
end Wach
def SenWeightsAt {l : ℕ} [Fact l.Prime] (P : LocPrime l) (H : LocHW l P) : Prop :=
  ∀ (K LL : FinExt l) (hg : Good K 1 LL) (lam : ↥(OL LL)),
    Standing P K LL (H.W K 1 LL hg).emb lam →
    ∀ g : (H.W K 1 LL hg).Gam, (((H.W K 1 LL hg).χΓ g : (↥(OL LL))ˣ) : ↥(OL LL)) = 1 + (l : ↥(OL LL)) →
    ∀ (h : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ℕ), (∀ i, 2 ≤ h i) →
    ∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Multiset ℤ),
      CrysWith (P.PD K) (H.W K 1 LL hg).emb T.ρ U → (∀ i, ∀ u ∈ U i, 0 ≤ u ∧ u ≤ (h i : ℤ)) →
      (∀ i, Concl (H.W K 1 LL hg) l lam T i ((H.W K 1 LL hg).γD T g) (U i)) ∧
      ∀ (χ₁ : ↥(GK K) →* (↥(OL LL))ˣ) (w : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ℤ)
        (hχ : IsCrysChar (P.PD K) (H.W K 1 LL hg).emb χ₁ w), (∀ i, 1 ≤ w i ∧ w i ≤ (h i : ℤ) - 1) →
        ∀ i, (∃ e b, IsInvMult (H.W K 1 LL hg) g (charLat ℚ_[l] Subtype.val_injective χ₁ hχ.1) i e b) ∧
          ∀ e b, IsInvMult (H.W K 1 LL hg) g (charLat ℚ_[l] Subtype.val_injective χ₁ hχ.1) i e b →
            Concl (H.W K 1 LL hg) l lam T i (twγ (H.W K 1 LL hg) g T b) ((U i).map fun u => u - w i)
def SenWeights : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI →
    ∀ (H : LocHW l P) (F : LocFon l P AI H), LocCmpT l P AI H F → SenWeightsAt P H
end GlobalTheory.IndefiniteRowSideFullHecke.SenWeightsAlt


