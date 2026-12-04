-- Prove2me | Definitions.hex_9e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableAutomorphicSpace
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableAutomorphicSpace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:34:22.789726+00:00
-- url     : https://prove2.me/theorems/9e18a19e-c14c-5202-8924-7e640ecb930d
-- title:
--   Is Square Integrable Automorphic Space
-- statement:
--   Definitions and structural lemmas for Is Square Integrable Automorphic Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsSquareIntegrableAutomorphicSpace.lean

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
open scoped TensorProduct
namespace GlobalTheory.ResW
def blkE {r s N : ℕ} (h : r + s = N) : Fin r ⊕ Fin s ≃ Fin N := finSumFinEquiv.trans (finCongr h)
def blkM (R : Type) [CommRing R] {r s N : ℕ} (h : r + s = N) :
    Matrix (Fin r) (Fin r) R × Matrix (Fin s) (Fin s) R →* Matrix (Fin N) (Fin N) R where
  toFun p := Matrix.reindex (blkE h) (blkE h) (Matrix.fromBlocks p.1 0 0 p.2)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
def blk {R : Type} [CommRing R] {r s N : ℕ} (h : r + s = N) : GL (Fin r) R × GL (Fin s) R →* GL (Fin N) R :=
  (Units.map (blkM R h)).comp MulEquiv.prodUnits.symm.toMonoidHom
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N r s m a : ℕ}
variable (E) in

def nu (t : ℝ) : HChar E := GlobalTheory.HeckeGal.Model.absPow E t
variable (E N r) in

def ctData : @Measure (BlockIx N r → Ad E) (borel _) × Set (BlockIx N r → Ad E) :=
  letI : MeasurableSpace (BlockIx N r → Ad E) := borel _
  Classical.epsilon fun p : Measure (BlockIx N r → Ad E) × Set (BlockIx N r → Ad E) =>
    p.1.IsAddHaarMeasure ∧ IsAddFundamentalDomain (ratN E N r) p.2 p.1 ∧ p.1 p.2 = 1
variable (r) in

def ct (f : GA E N → ℂ) (g : GA E N) : ℂ :=
  letI : MeasurableSpace (BlockIx N r → Ad E) := borel _
  ∫ x in (ctData E N r).2, f (unip x * g) ∂(ctData E N r).1
def cl (h : r + s = N) (φ : Sm E N) (p : GA E r × GA E s) : ℂ :=
  ct r φ.1 (blk h p) * ((chiDet r (nu E (-(s : ℝ) / 2)) p.1 : ℂˣ) : ℂ) * ((chiDet s (nu E ((r : ℝ) / 2)) p.2 : ℂˣ) : ℂ)
def evAt (g : GA E N) : Sm E N →ₗ[ℂ] ℂ := (LinearMap.proj g).comp (Sm E N).subtype
def ev2 (T : Sm E r ⊗[ℂ] Sm E s) (p : GA E r × GA E s) : ℂ :=
  TensorProduct.lid ℂ ℂ (TensorProduct.map (evAt p.1) (evAt p.2) T)
variable (E N) in

def Aut : Submodule ℂ (Sm E N) := Submodule.span ℂ {φ | IsAutForm φ}
variable (E N) in

def AutT (M : Type) [AddCommGroup M] [Module ℂ M] : Submodule ℂ (Sm E N ⊗[ℂ] M) :=
  Submodule.map₂ (TensorProduct.mk ℂ (Sm E N) M) (Aut E N) ⊤
def IsCTMap (h : r + s = N) (c : Sm E N →ₗ[ℂ] Sm E r ⊗[ℂ] Sm E s) : Prop :=
  ∀ φ, IsAutForm φ → c φ ∈ Submodule.map₂ (TensorProduct.mk ℂ (Sm E r) (Sm E s)) (Aut E r) (Aut E s) ∧
    ∀ p, ev2 (c φ) p = cl h φ p
def cT (h : r + s = N) : Sm E N →ₗ[ℂ] Sm E r ⊗[ℂ] Sm E s := Classical.epsilon (IsCTMap h)
def AutSp (V : Submodule ℂ (Sm E N)) : Prop := (∀ φ ∈ V, IsAutForm φ) ∧ IsStable V
section Passive
variable {M : Type} [AddCommGroup M] [Module ℂ M]
def con (ℓ : M →ₗ[ℂ] ℂ) : Sm E r ⊗[ℂ] M →ₗ[ℂ] Sm E r :=
  (TensorProduct.rid ℂ (Sm E r)).toLinearMap ∘ₗ LinearMap.lTensor (Sm E r) ℓ
def sl (S : Submodule ℂ (Sm E r ⊗[ℂ] M)) : Submodule ℂ (Sm E r) := ⨆ ℓ : M →ₗ[ℂ] ℂ, S.map (con ℓ)
def Stab1 (S : Submodule ℂ (Sm E r ⊗[ℂ] M)) : Prop := ∀ o : Op E r, ∀ T ∈ S, LinearMap.rTensor M (act o) T ∈ S
def tp (W : Submodule ℂ (Sm E r)) (W' : Submodule ℂ M) : Submodule ℂ (Sm E r ⊗[ℂ] M) :=
  Submodule.map₂ (TensorProduct.mk ℂ (Sm E r) M) W W'
end Passive
def Stab2 (S : Submodule ℂ (Sm E r ⊗[ℂ] Sm E s)) : Prop := ∀ o : Op E s, ∀ T ∈ S, LinearMap.lTensor (Sm E r) (act o) T ∈ S
def slc (h : r + s = N) (g : GA E r) : Sm E N →ₗ[ℂ] Sm E s :=
  (TensorProduct.lid ℂ (Sm E s)).toLinearMap ∘ₗ LinearMap.rTensor (Sm E s) (evAt g) ∘ₗ cT h
variable (E) in

abbrev Letter : Type := Σ a : ℕ, CuspSub E a
def wsize (u : List (Letter E)) : ℕ := (u.map (·.1)).sum
noncomputable def Vec : List (Letter E) → Type
  | [] => PUnit
  | x :: u => x.2.V × Vec u
noncomputable def IsCT : (u : List (Letter E)) → Vec u → (N m : ℕ) → wsize u + m = N → Sm E m → Sm E N → Prop
  | [], _, _, _, _, ψ, φ => HEq ψ φ
  | x :: u, f, _, m, h, ψ, φ => ∀ g : GA E x.1, IsCT u f.2 (wsize u + m) m rfl (f.1.1.1 g • ψ)
      (slc (r := x.1) (s := wsize u + m) (by simpa [wsize, add_assoc] using h) g φ)
theorem IsCT.lin : ∀ (u : List (Letter E)) (f : Vec u) (N m : ℕ) (h : wsize u + m = N) (c : ℂ) (ψ ψ' : Sm E m)
    (φ φ' : Sm E N), IsCT u f N m h ψ φ → IsCT u f N m h ψ' φ' → IsCT u f N m h (c • ψ + ψ') (c • φ + φ')
  | [], _, N, m, h, c, ψ, ψ', φ, φ', h1, h2 => by
    obtain rfl : m = N := by simpa [wsize] using h
    obtain rfl := eq_of_heq h1
    obtain rfl := eq_of_heq h2
    exact HEq.rfl
  | x :: u, f, N, m, h, c, ψ, ψ', φ, φ', h1, h2 => fun g => by
    have := IsCT.lin u f.2 _ m rfl c _ _ _ _ (h1 g) (h2 g)
    rwa [smul_comm c, ← smul_add, ← map_smul, ← map_add] at this
theorem IsCT.zero : ∀ (u : List (Letter E)) (f : Vec u) (N m : ℕ) (h : wsize u + m = N), IsCT u f N m h 0 0
  | [], _, N, m, h => by
    obtain rfl : m = N := by simpa [wsize] using h
    exact HEq.rfl
  | x :: u, f, N, m, h => fun g => by
    rw [smul_zero, map_zero]
    exact IsCT.zero u f.2 _ m rfl
def DerW (u : List (Letter E)) (h : wsize u + m = N) (V : Submodule ℂ (Sm E N)) : Submodule ℂ (Sm E m) where
  carrier := {ψ | ∀ f : Vec u, ∃ φ ∈ V, IsCT u f N m h ψ φ}
  add_mem' := fun {ψ ψ'} h1 h2 f => by
    obtain ⟨φ, a1, b1⟩ := h1 f
    obtain ⟨φ', a2, b2⟩ := h2 f
    exact ⟨φ + φ', add_mem a1 a2, by simpa using IsCT.lin u f N m h 1 _ _ _ _ b1 b2⟩
  zero_mem' := fun f => ⟨0, zero_mem _, IsCT.zero u f N m h⟩
  smul_mem' := fun c ψ h1 f => by
    obtain ⟨φ, a1, b1⟩ := h1 f
    exact ⟨c • φ, V.smul_mem c a1, by simpa using IsCT.lin u f N m h c _ _ _ _ b1 (IsCT.zero u f N m h)⟩
def Pos (u : List (Letter E)) : Prop := ∀ x ∈ u, 1 ≤ x.1
def HasWord (V : Submodule ℂ (Sm E N)) (u : List (Letter E)) : Prop :=
  Pos u ∧ ∃ h : wsize u + 0 = N, DerW u h V ≠ ⊥
def Wd (V : Submodule ℂ (Sm E N)) (X : List (Letter E)) : Prop := ∀ u, HasWord V u → u.Perm X
variable (E N) in

def zc : Module.End ℂ (Sm E N) := lie E N fun i j => if i = j then 1 else 0
def cex (x : Letter E) : ℂ := Classical.epsilon fun c : ℂ => ∀ φ ∈ x.2.V, zc E x.1 φ = c • φ
def rexp (x : Letter E) : ℝ := (cex x).re / (x.1 * Module.finrank ℚ E)
def tw (x : Letter E) (t : ℝ) : Letter E := ⟨x.1, x.2.twist (nu E t)⟩
def upart (x : Letter E) : Letter E := tw x (-rexp x)
def IntDiff (u : List (Letter E)) : Prop := ∀ x ∈ u, ∀ y ∈ u, ∀ t : ℝ, y = tw x t → ∃ k : ℤ, t = k
def seg (x : Letter E) (d : ℕ) (c : ℝ) : List (Letter E) := List.ofFn fun i : Fin d => tw x (c - spehExp d i)
def IsExp (h : r + s = N) (V : Submodule ℂ (Sm E N)) (c : ℂ) : Prop :=
  ∃ T ∈ V.map (cT h), T ≠ 0 ∧ LinearMap.rTensor (Sm E s) (zc E r) T = c • T
def Neg (t : ℝ) (V : Submodule ℂ (Sm E N)) : Prop :=
  ∀ (r s : ℕ) (h : r + s = N), 0 < r → 0 < s → ∀ c, IsExp h V c → c.re < r * Module.finrank ℚ E * t
def Ess (t : ℝ) (V : Submodule ℂ (Sm E N)) : Prop :=
  AutSp V ∧ (∃ c : ℂ, c.re = N * Module.finrank ℚ E * t ∧ ∀ φ ∈ V, zc E N φ = c • φ) ∧ Neg t V
def SatVec (φ : Sm E N) (B : HeightOneSpectrum (𝓞 E) → Multiset ℂˣ) : Prop :=
  ∀ᶠ v in Filter.cofinite, GlobalTheory.LFun.IsSatVecGL v ((finRep E N).comp (locGL E N v)) φ (B v)
def SatFam (V : Submodule ℂ (Sm E N)) (B : HeightOneSpectrum (𝓞 E) → Multiset ℂˣ) : Prop := ∀ φ ∈ V, φ ≠ 0 → SatVec φ B
def SatWord (u : List (Letter E)) (B : HeightOneSpectrum (𝓞 E) → Multiset ℂˣ) : Prop :=
  ∀ᶠ v in Filter.cofinite, ∃ C : Fin u.length → Multiset ℂˣ,
    (∀ i, (CG.mk (u.get i).2).HasSat v (C i)) ∧ ∑ i, C i = B v
def IsSquareIntegrableAutomorphicSpace (V : Submodule ℂ (Sm E N)) : Prop := AutSp V ∧ ∀ φ ∈ V, IsSqInt φ.1
variable (E N) in

def SegAt : Prop := ∀ (t : ℝ) (V : Submodule ℂ (Sm E N)) (B : HeightOneSpectrum (𝓞 E) → Multiset ℂˣ) (u : List (Letter E)),
  Ess t V → SatFam V B → HasWord V u → IntDiff u → ∃ (x : Letter E) (d : ℕ), 1 ≤ d ∧ rexp x = 0 ∧ u.Perm (seg x d t)
def IntInf (V : Submodule ℂ (Sm E N)) : Prop :=
  ∃ (τ : E →+* ℂ) (μ : Multiset ℂ), HasInfCharGL V τ μ ∧ ∀ z ∈ μ, ∀ z' ∈ μ, ∃ k : ℤ, z - z' = k
def SpehShape (V : Submodule ℂ (Sm E N)) {a : ℕ} (π : CuspSub E a) (d : ℕ) : Prop :=
  d * a = N ∧ π.IsUnitary ∧ IsNormalised π ∧ HasSpehComp V π d
def DiscSpehInt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ), 1 ≤ N → ∀ V : Submodule ℂ (Sm E N),
    IsDiscrete V → IntInf V → ∃ (a d : ℕ) (π : CuspSub E a), SpehShape V π d
end GlobalTheory.ResW
end


