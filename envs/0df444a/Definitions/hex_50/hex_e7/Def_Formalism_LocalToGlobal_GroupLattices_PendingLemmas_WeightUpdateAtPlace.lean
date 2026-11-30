-- Prove2me | Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:17:56.472432+00:00
-- url     : https://prove2.me/theorems/50e7bd3a-d70d-5a01-bd9c-db78b77216d4
-- title:
--   Weight Update At Place
-- statement:
--   Definitions and structural lemmas for Weight Update At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
section Lev
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf} (C : Level P)
theorem lsmul_one (L : P.Tup) : C.smul 1 L = L := by
  funext v
  ext x
  simp [Level.smul]
theorem lsmul_mul (γ γ' : C.Γ) (L : P.Tup) : C.smul (γ * γ') L = C.smul γ (C.smul γ' L) := by
  funext v
  ext x
  simp [Level.smul, Matrix.mulVec_mulVec]
theorem lsmul_inv_lsmul (γ : C.Γ) (L : P.Tup) : C.smul γ⁻¹ (C.smul γ L) = L := by
  rw [← lsmul_mul, inv_mul_cancel, lsmul_one]
def orbS : Setoid P.Tup where
  r L L' := ∃ γ : C.Γ, L' = C.smul γ L
  iseqv :=
    { refl := fun L => ⟨1, (lsmul_one C L).symm⟩
      symm := fun {L L'} h => by
        obtain ⟨γ, h⟩ := h
        exact ⟨γ⁻¹, by rw [h, lsmul_inv_lsmul]⟩
      trans := fun {L L' L''} h h' => by
        obtain ⟨γ, h⟩ := h
        obtain ⟨γ', h'⟩ := h'
        exact ⟨γ' * γ, by rw [h', h, lsmul_mul]⟩ }
def can (L : P.Tup) : P.Tup := (Quotient.mk (orbS C) L).out
theorem can_rel (L : P.Tup) : ∃ γ : C.Γ, L = C.smul γ (can C L) := by
  exact Quotient.mk_out (s := orbS C) L
theorem can_eq {L L' : P.Tup} (h : ∃ γ : C.Γ, L' = C.smul γ L) : can C L = can C L' := by
  unfold can
  rw [Quotient.sound (s := orbS C) h]
theorem can_can (L : P.Tup) : can C (can C L) = can C L := by
  exact can_eq C (can_rel C L)
def repC (h : C.FinClasses) : Finset P.Tup := by
  classical exact (Classical.choose h).image (can C)
theorem mem_repC (h : C.FinClasses) (L0 : P.Tup) : L0 ∈ repC C h ↔ ∃ L ∈ Classical.choose h, can C L = L0 := by
  classical
  unfold repC
  exact Finset.mem_image
theorem repC_ex (h : C.FinClasses) (L : P.Tup) (hL : P.IsLatTup L) :
    ∃! L0 : P.Tup, L0 ∈ repC C h ∧ ∃ γ : C.Γ, L = C.smul γ L0 := by
  obtain ⟨L₀, hL₀, γ, hγ⟩ := (Classical.choose_spec h).2 L hL
  obtain ⟨γ', hγ'⟩ := can_rel C L₀
  refine ⟨can C L₀, ⟨(mem_repC C h _).mpr ⟨L₀, hL₀, rfl⟩, γ * γ', by rw [hγ, lsmul_mul, ← hγ']⟩, ?_⟩
  rintro L1 ⟨h1, δ, hδ⟩
  have e1 : can C L1 = L1 := by
    obtain ⟨M, _, rfl⟩ := (mem_repC C h L1).mp h1
    exact can_can C M
  have e2 : can C L₀ = can C L := can_eq C ⟨γ, hγ⟩
  have e3 : can C L1 = can C L := can_eq C ⟨δ, hδ⟩
  rw [← e1, e3, e2]
def stabConj (δ : C.Γ) (L : P.Tup) :
    {γ : C.Γ // C.smul γ (C.smul δ L) = C.smul δ L} ≃ {γ : C.Γ // C.smul γ L = L} where
  toFun γ := ⟨δ⁻¹ * γ.1 * δ, by rw [lsmul_mul, lsmul_mul, γ.2, lsmul_inv_lsmul]⟩
  invFun γ := ⟨δ * γ.1 * δ⁻¹, by rw [lsmul_mul, lsmul_mul, lsmul_inv_lsmul, γ.2]⟩
  left_inv γ := by
    apply Subtype.ext
    show δ * (δ⁻¹ * γ.1 * δ) * δ⁻¹ = γ.1
    group
  right_inv γ := by
    apply Subtype.ext
    show δ⁻¹ * (δ * γ.1 * δ⁻¹) * δ = γ.1
    group
theorem card_stab_smul (δ : C.Γ) (L : P.Tup) :
    Nat.card {γ : C.Γ // C.smul γ (C.smul δ L) = C.smul δ L} = Nat.card {γ : C.Γ // C.smul γ L = L} := by
  exact Nat.card_congr (stabConj C δ L)
end Lev
section Levels
variable {p : ℕ} {G : GAtP p} {Fl : Fills G} (Lv : Levels Fl)
@[instance_reducible]
def compFintype : ∀ j, Fintype (Lv.comp j)
  | 0 => G.finComp
  | j + 1 => Lv.finS j
def repOf (h : ∀ j c, (Lv.lev j c).FinClasses) (j : ℕ) : Finset (Lv.comp j × (Fl.Pj j).Tup) := by
  classical
  letI := compFintype Lv j
  exact Finset.univ.biUnion fun c => (repC (Lv.lev j c) (h j c)).image fun L => (c, L)
theorem mem_repOf (h : ∀ j c, (Lv.lev j c).FinClasses) (j : ℕ) (c : Lv.comp j) (L : (Fl.Pj j).Tup) :
    (c, L) ∈ repOf Lv h j ↔ L ∈ repC (Lv.lev j c) (h j c) := by
  classical
  simp only [repOf, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨c', L', hL', rfl, rfl⟩
    exact hL'
  · intro hL
    exact ⟨c, L, hL, rfl, rfl⟩
theorem repOf_ex (h : ∀ j c, (Lv.lev j c).FinClasses) :
    ∀ j (c : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
      ∃! L0 : (Fl.Pj j).Tup, (c, L0) ∈ repOf Lv h j ∧ ∃ γ : (Lv.lev j c).Γ, L = (Lv.lev j c).smul γ L0 := by
  intro j c L hL
  obtain ⟨L0, ⟨h1, hγ⟩, huniq⟩ := repC_ex (Lv.lev j c) (h j c) L hL
  exact ⟨L0, ⟨(mem_repOf Lv h j c L0).mpr h1, hγ⟩,
    fun L1 hL1 => huniq L1 ⟨(mem_repOf Lv h j c L1).mp hL1.1, hL1.2⟩⟩
def FinStab : Prop :=
  ∀ j (c : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    Finite {γ : (Lv.lev j c).Γ // (Lv.lev j c).smul γ L = L}
def dGOf (h : ∀ j c, (Lv.lev j c).FinClasses) (j : ℕ) : ℕ :=
  (repOf Lv h j).sup fun La =>
    padicValNat p (Nat.card {γ : (Lv.lev j La.1).Γ // (Lv.lev j La.1).smul γ La.2 = La.2})
theorem dG_spec (h : ∀ j c, (Lv.lev j c).FinClasses) :
    ∀ j (c : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
      padicValNat p (Nat.card {γ : (Lv.lev j c).Γ // (Lv.lev j c).smul γ L = L}) ≤ dGOf Lv h j := by
  intro j c L hL
  obtain ⟨L0, ⟨h1, γ0, hγ0⟩, _⟩ := repOf_ex Lv h j c L hL
  have hc := card_stab_smul (Lv.lev j c) γ0 L0
  rw [hγ0, hc]
  exact Finset.le_sup (f := fun La : Lv.comp j × (Fl.Pj j).Tup =>
    padicValNat p (Nat.card {γ : (Lv.lev j La.1).Γ // (Lv.lev j La.1).smul γ La.2 = La.2})) h1
end Levels
section Unif
variable {p : ℕ} (G : GAtP p)
def vpOf : G.O := Classical.choose (IsDiscreteValuationRing.exists_irreducible G.O)
theorem vpOf_irreducible : Irreducible (vpOf G) := by
  exact Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible G.O)
def eOOf (h0 : (p : G.O) ≠ 0) : ℕ :=
  Classical.choose (IsDiscreteValuationRing.associated_pow_irreducible h0 (vpOf_irreducible G))
theorem eOOf_spec (h0 : (p : G.O) ≠ 0) : Associated (p : G.O) (vpOf G ^ eOOf G h0) := by
  exact Classical.choose_spec (IsDiscreteValuationRing.associated_pow_irreducible h0 (vpOf_irreducible G))
end Unif
abbrev sysOf {p : ℕ} [Fact p.Prime] (G : GAtP p) (Fl : Fills G) (Lv : Levels Fl) (Ch : Chain Lv)
    (std : ∀ v, Std p (G.P.n' v) G.P.m Fl.t Fl.mm Fl.c G.P.r (Fl.TT v) (Fl.a v) (Fl.b v) (G.P.lam0 v) (Fl.w v))
    (hfin : ∀ j c, (Lv.lev j c).FinClasses) (h0 : (p : G.O) ≠ 0) (om : ∀ v, OmBasis p (G.P.n' v)) : Sys p where
  G := G
  Fl := Fl
  Lv := Lv
  Ch := Ch
  std := std
  vp := vpOf G
  unif := vpOf_irreducible G
  eO := eOOf G h0
  eO_spec := eOOf_spec G h0
  dG := dGOf Lv hfin
  dG_spec := fun j _ => dG_spec Lv hfin j
  om := om
section OverSys
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def Aw (_v : X.Pl) (j : ℕ) : Type := X.Lt j × X.Lt (j + 1)
def aw (v : X.Pl) (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) : Aw X v j :=
  ((La.1, Function.update La.2 (X.vJ j v) ⊥), (La'.1, Function.update La'.2 (X.vJ (j + 1) v) ⊥))
end OverSys
end Formalism.L2.G.Pend


