-- Prove2me | Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:02:26.309911+00:00
-- url     : https://prove2.me/theorems/343d368e-05a5-5bc3-a8c5-abc747f51a34
-- title:
--   Tc Anti
-- statement:
--   Definitions and structural lemmas for Tc Anti, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/TcAnti.lean

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil
namespace UpperTheory.V.Hi
structure IwaData (G : Type) [Group G] where
  Nf : Subgroup G
  Tf : Subgroup G
  N : Subgroup G
  T : Subgroup G
  Tc : ℕ → Subgroup G
  Nm : ℕ → Subgroup G
  P : Submonoid G
  z : G
namespace IwaData
variable {G : Type} [Group G] (D : IwaData G)
structure Ax : Prop where
  N_le : D.N ≤ D.Nf
  T_le : D.T ≤ D.Tf
  P_le : ∀ a ∈ D.P, a ∈ D.Tf
  z_mem : D.z ∈ D.P
  Tc_le : ∀ c, D.Tc c ≤ D.T
  Tc_anti : Antitone D.Tc
  Nm_anti : Antitone D.Nm
  comm : ∀ s ∈ D.Tf, ∀ t ∈ D.Tf, s * t = t * s
  Tf_Nf : ∀ t ∈ D.Tf, ∀ x ∈ D.Nf, t * x * t⁻¹ ∈ D.Nf
  T_N : ∀ t ∈ D.T, ∀ x ∈ D.N, t * x * t⁻¹ ∈ D.N
  T_Nm : ∀ c, ∀ t ∈ D.T, ∀ y ∈ D.Nm c, t * y * t⁻¹ ∈ D.Nm c
  P_N : ∀ a ∈ D.P, ∀ x ∈ D.N, a * x * a⁻¹ ∈ D.N
  P_Nm : ∀ c, ∀ a ∈ D.P, ∀ y ∈ D.Nm c, a⁻¹ * y * a ∈ D.Nm c
  z_Nm : ∀ c, ∀ y ∈ D.Nm c, D.z⁻¹ * y * D.z ∈ D.Nm (c + 1)
  swap : ∀ c, ∀ y ∈ D.Nm c, ∀ x ∈ D.N, ∃ x' ∈ D.N, ∃ t ∈ D.Tc c, ∃ y' ∈ D.Nm c, y * x = x' * t * y'
  uniq : ∀ x ∈ D.Nf, ∀ t ∈ D.Tf, ∀ y ∈ D.Nm 0, x * t * y = 1 → x = 1 ∧ t = 1
  fin_N : ∀ a ∈ D.P, (D.N.map (MulAut.conj a).toMonoidHom).relIndex D.N ≠ 0
  fin_Nm : ∀ c, (D.Nm c).relIndex (D.Nm 0) ≠ 0
  fin_Tc : ∀ c, (D.Tc c).relIndex D.T ≠ 0
  exh : ∀ x ∈ D.Nf, ∃ k : ℕ, D.z ^ k * x * (D.z ^ k)⁻¹ ∈ D.N
  exists_pow_mul_inv_mem : ∀ a ∈ D.P, ∃ k : ℕ, D.z ^ k * a⁻¹ ∈ D.P
  gen : ∀ t ∈ D.Tf, ∃ s ∈ D.T, ∃ a ∈ D.P, ∃ b ∈ D.P, t = s * a * b⁻¹
def toIwa (h : D.Ax) : Iwa G :=
  ⟨D.Nf, D.Tf, D.N, D.T, D.Tc, D.Nm, D.P, D.z, h.N_le, h.T_le, h.P_le, h.z_mem, h.Tc_le, h.Tc_anti, h.Nm_anti, h.comm, h.Tf_Nf,
    h.T_N, h.T_Nm, h.P_N, h.P_Nm, h.z_Nm, h.swap, h.uniq, h.fin_N, h.fin_Nm, h.fin_Tc, h.exh, h.exists_pow_mul_inv_mem, h.gen⟩
end IwaData
def piData {σ : Type} {G : σ → Type} [∀ v, Group (G v)] (I : ∀ v, Iwa (G v)) : IwaData (∀ v, G v) where
  Nf := Subgroup.pi Set.univ fun v => (I v).Nf
  Tf := Subgroup.pi Set.univ fun v => (I v).Tf
  N := Subgroup.pi Set.univ fun v => (I v).N
  T := Subgroup.pi Set.univ fun v => (I v).T
  Tc c := Subgroup.pi Set.univ fun v => (I v).Tc c
  Nm c := Subgroup.pi Set.univ fun v => (I v).Nm c
  P := Submonoid.pi Set.univ fun v => (I v).P
  z v := (I v).z
section Lin
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
def Kc (c : ℕ) : Subgroup (GL (Fin n) k) :=
  (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[k] ^ c))).ker.map
    (GeneralLinearGroup.map (algebraMap 𝒪[k] k))
def unif : kˣ := Classical.epsilon fun x : kˣ => valuation k (x : k) = uniformizer k
def Uo : Subgroup kˣ where
  carrier := {t | valuation k (t : k) = 1}
  one_mem' := by simp
  mul_mem' {s t} hs ht := by
    have h1 : valuation k (s : k) = 1 := hs
    have h2 : valuation k (t : k) = 1 := ht
    simp [h1, h2]
  inv_mem' {t} ht := by
    have h1 : valuation k (t : k) = 1 := ht
    simp [h1]
def Uc (c : ℕ) : Subgroup kˣ :=
  (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[k] ^ c)).toMonoidHom).ker.map
    (Units.map (algebraMap 𝒪[k] k).toMonoidHom)
def upow (a : Fin n → ℤ) : GL (Fin n) k := diagT k (Fin n) fun i => unif k ^ a i
def al (j : ℕ) : GL (Fin n) k := upow k n fun i => if (i : ℕ) < j then 1 else 0
def glData : IwaData (GL (Fin n) k) where
  Nf := unipB k (Fin n)
  Tf := (diagT k (Fin n)).range
  N := unipB k (Fin n) ⊓ KO k (Fin n)
  T := (torusO k (Fin n)).map (diagT k (Fin n))
  Tc c := (torusO k (Fin n)).map (diagT k (Fin n)) ⊓ Kc k n (c + 1)
  Nm c := (unipB k (Fin n)).comap (GlobalTheory.CuspRep.invT n k) ⊓ Kc k n (c + 1)
  P :=
    { carrier := {g | ∃ a : Fin n → ℤ, Antitone a ∧ g = upow k n a}
      one_mem' := ⟨0, fun _ _ _ => le_rfl, by
        rw [upow, ← (diagT k (Fin n)).map_one]; congr 1; funext i; simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine ⟨a + b, ha.add hb, ?_⟩
        rw [upow, upow, upow, ← map_mul]
        congr 1
        funext i
        simp [_root_.zpow_add] }
  z := upow k n fun i => (n : ℤ) - 1 - (i : ℕ)
def eT (i : Fin n) : Uo k →* (glData k n).T where
  toFun y := ⟨diagT k (Fin n) (Pi.mulSingle i (y : kˣ)), Pi.mulSingle i (y : kˣ), fun j => by
    by_cases h : j = i
    · subst h
      rw [Pi.mulSingle_eq_same]; exact y.2
    · simp [Pi.mulSingle_eq_of_ne h], rfl⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [Pi.mulSingle_mul])
end Lin
end UpperTheory.V.Hi


