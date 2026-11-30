-- Prove2me | Definitions.hex_e4.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RadicalNoFixedVectors
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RadicalNoFixedVectors
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:21:30.962103+00:00
-- url     : https://prove2.me/theorems/e4cec28d-fb27-4c32-b53b-8b4f829a48ad
-- title:
--   Radical No Fixed Vectors
-- statement:
--   Definitions and structural lemmas for Radical No Fixed Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/RadicalNoFixedVectors.lean

import Mathlib
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison
def radical (k : Type) [CommRing k] (r a : ℕ) : Set (GL (Fin r) k) :=
  {u | ∀ i j : Fin r, (u : Matrix (Fin r) (Fin r) k) i j ≠ (1 : Matrix (Fin r) (Fin r) k) i j → i.val < a ∧ a ≤ j.val}
def NoFixed {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V) (S : Set G) : Prop :=
  ∀ x : V, (∀ u ∈ S, τ u x = x) → x = 0
def HypH {P : Type} {k : P → Type} [∀ v, CommRing (k v)] {r : ℕ} {V : P → Type} [∀ v, AddCommGroup (V v)]
    [∀ v, Module ℂ (V v)] (τ : ∀ v, Representation ℂ (GL (Fin r) (k v)) (V v)) : Prop :=
  ∀ a : ℕ, 0 < a → a < r → ∃ v, NoFixed (τ v) (radical (k v) r a)
def IsSubrep {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ G V) (π : Representation ℂ G W) : Prop :=
  ∃ T : V →ₗ[ℂ] W, Function.Injective T ∧ ∀ t : G, T ∘ₗ τ t = π t ∘ₗ T
def InSeries {g : ℕ} [Fact g.Prime] (ω : Fbar g →*₀ ℂ) {r : ℕ} (f : (ZMod g)[X]) {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GL (Fin r) (ZMod g)) V) : Prop :=
  τ.IsIrreducible ∧
  ∃ (b : Fin r → ℕ) (φ : ℕ → (ZMod g)[X]) (x : ℕ → Fbar g) (n : ℕ)
    (ρ : Representation ℂ (blockTri (κ := ZMod g) b) (Fin n → ℂ)),
    (∀ c ∈ Finset.univ.image b, (φ c).Monic ∧ Irreducible (φ c) ∧
      (φ c).natDegree = Fintype.card {i : Fin r // b i = c} ∧ x c ∈ rootsBar (φ c) ∧ x c ≠ 0) ∧
    f = ∏ c ∈ Finset.univ.image b, φ c ∧
    IsCuspDatum b ρ ∧
    (∀ p, ρ.character p = ∏ c ∈ Finset.univ.image b, cuspVal ω (x c) (blkMat b c p)) ∧
    IsSubrep τ (parInd b ρ)
def readAt {E : Type} [Field E] [NumberField E] [StarRing E] {gp : Fin 2 → ℕ} [∀ i, Fact (gp i).Prime] {pb : Fin 2 → 𝓞 E}
    (hT : IsTypeDatum gp pb) {r : ℕ} (i : Fin 2) (v : ↥(primesOf (pb i))) {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GL (Fin r) (kP v.1)) V) : Representation ℂ (GL (Fin r) (ZMod (gp i))) V :=
  MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (resIso hT i v : ZMod (gp i) →+* kP v.1))
def FixedVectorBlocks : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (r : ℕ) (b : Fin r → ℕ) (W : Type) [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (blockTri (κ := k) b) W), IsCuspDatum b ρ →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (GL (Fin r) k) V), IsSubrep τ (parInd b ρ) →
    ∀ a : ℕ, 0 < a → a < r → ¬ NoFixed τ (radical k r a) →
      ∃ J ⊆ Finset.univ.image b, a = ∑ c ∈ J, Fintype.card {i : Fin r // b i = c}
def FixedVectorDivisor : Prop :=
  ∀ (g : ℕ) [Fact g.Prime] (ω : Fbar g →*₀ ℂ), Function.Injective ω →
    ∀ (r : ℕ) (f : (ZMod g)[X]) (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (GL (Fin r) (ZMod g)) V),
      InSeries ω f τ → ∀ a : ℕ, 0 < a → a < r → ¬ NoFixed τ (radical (ZMod g) r a) →
        ∃ q : (ZMod g)[X], q ∣ f ∧ q.natDegree = a
def HypHOfNoDivisor : Prop :=
  ∀ (g : ℕ) [Fact g.Prime] (ω : Fbar g →*₀ ℂ), Function.Injective ω →
    ∀ (r : ℕ) (P : Type) (f : P → (ZMod g)[X]) (V : P → Type) [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
      (τ : ∀ v, Representation ℂ (GL (Fin r) (ZMod g)) (V v)), (∀ v, InSeries ω (f v) (τ v)) →
      (∀ a : ℕ, 1 ≤ a → 2 * a ≤ r → ∃ v, ¬ ∃ q : (ZMod g)[X], q ∣ f v ∧ q.natDegree = a) →
      HypH (k := fun _ => ZMod g) τ
def GoodTupleHypH : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (gp : Fin 2 → ℕ) [∀ i, Fact (gp i).Prime] (pb : Fin 2 → 𝓞 E)
    (hT : IsTypeDatum gp pb) (r m : ℕ) (K : Type) [Field K] (σ : K →+* ℂ)
    (χ : ℕ → ∀ PP : Pl E, (kP PP)ˣ →* Kˣ) (ω : ∀ i, Fbar (gp i) →*₀ ℂ), (∀ i, Function.Injective (ω i)) →
    ∀ (f : ∀ i, ↥(primesOf (pb i)) → (ZMod (gp i))[X]), IsGoodTuple hT r m σ χ ω f →
    ∀ (V : ∀ i, ↥(primesOf (pb i)) → Type) [∀ i v, AddCommGroup (V i v)] [∀ i v, Module ℂ (V i v)]
      (τ : ∀ i (v : ↥(primesOf (pb i))), Representation ℂ (GL (Fin r) (kP v.1)) (V i v)),
      (∀ i v, InSeries (ω i) (f i v) (readAt hT i v (τ i v))) →
      HypH (k := fun v : ↥(primesOf (pb 0)) => kP v.1) (τ 0)
open Classical in

def GoodCharHypH : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (gp : Fin 2 → ℕ) [∀ i, Fact (gp i).Prime] (pb : Fin 2 → 𝓞 E)
    (hT : IsTypeDatum gp pb) (r m : ℕ) (K : Type) [Field K] (σ : K →+* ℂ)
    (χ : ℕ → ∀ PP : Pl E, (kP PP)ˣ →* Kˣ) (ω : ∀ i, Fbar (gp i) →*₀ ℂ), (∀ i, Function.Injective (ω i)) →
    ∀ Xg : Finset (G0 (primesOf (pb 0 * pb 1)) r → K), (∀ c ∈ Xg, (fun t => σ (c t)) ∈ goodChars hT r m σ χ ω) →
    ∀ c ∈ Xg, ∀ (n : ℕ) (τ : Representation ℂ (G0 (primesOf (pb 0 * pb 1)) r) (Fin n → ℂ)),
      (∀ t, τ.character t = σ (c t)) →
      ∀ a : ℕ, 0 < a → a < r → ∃ v : ↥(primesOf (pb 0)),
        NoFixed τ ((fun u => (Pi.mulSingle (toBoth hT 0 v) u : G0 (primesOf (pb 0 * pb 1)) r)) ''
          radical (kP (toBoth hT 0 v).1) r a)
example (P : Type) (k : Type) [Field k] (r : ℕ) (hr : 2 ≤ r) :
    ¬ HypH (k := fun _ : P => k) (fun _ => Representation.trivial ℂ (GL (Fin r) k) ℂ) := by
  intro h
  obtain ⟨v, hv⟩ := h 1 one_pos hr
  exact one_ne_zero (hv 1 fun _ _ => rfl)
example (k : Type) [Field k] (u : GL (Fin 2) k) : u ∈ radical k 2 1 ↔
    (u : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 ∧ (u : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
      (u : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := by
  simp [radical, Fin.forall_fin_two]
end GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors


