-- Prove2me | Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T01:11:36.948456+00:00
-- url     : https://prove2.me/theorems/9db7664f-599f-5c35-8ba6-fc8850dd0fef
-- title:
--   Hermitian Space Base Lattice Eq Frame Lattice
-- statement:
--   Definitions and structural lemmas for Hermitian Space Base Lattice Eq Frame Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_AdelicU_absFin_add_le
import Theorems.hex_c2.hex_1f.Thm_GlobalTheory_AdelicU_absFin_neg
import Theorems.hex_64.hex_89.Thm_GlobalTheory_AdelicU_absFin_tmul_le
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (E) in

def intLoc (v : HeightOneSpectrum (𝓞 F)) : Subring (Fv F v ⊗[F] E) where
  carrier := AddSubgroup.closure {z | ∃ a ∈ v.adicCompletionIntegers F, ∃ x : 𝓞 E, z = a ⊗ₜ[F] (x : E)}
  zero_mem' := zero_mem _
  add_mem' := add_mem
  neg_mem' := neg_mem
  one_mem' := AddSubgroup.subset_closure ⟨1, one_mem _, 1, rfl⟩
  mul_mem' := by
    intro y z hy hz
    induction hy, hz using AddSubgroup.closure_induction₂ with
    | mem y z hy hz =>
      obtain ⟨a, ha, x, rfl⟩ := hy
      obtain ⟨b, hb, x', rfl⟩ := hz
      exact AddSubgroup.subset_closure ⟨a * b, mul_mem ha hb, x * x', by simp⟩
    | zero_left => rw [zero_mul]; exact zero_mem _
    | zero_right => rw [mul_zero]; exact zero_mem _
    | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
    | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | neg_left _ _ _ _ h => rw [neg_mul]; exact neg_mem h
    | neg_right _ _ _ _ h => rw [mul_neg]; exact neg_mem h
variable {F}
omit [NumberField E] in
theorem tmul_mem_intLoc {v : HeightOneSpectrum (𝓞 F)} {a : Fv F v} (ha : a ∈ v.adicCompletionIntegers F) (x : 𝓞 E) :
    a ⊗ₜ[F] (x : E) ∈ intLoc F E v := AddSubgroup.subset_closure ⟨a, ha, x, rfl⟩
omit [NumberField E] in
theorem intLoc_induction {v : HeightOneSpectrum (𝓞 F)} {p : Fv F v ⊗[F] E → Prop}
    (h1 : ∀ a ∈ v.adicCompletionIntegers F, ∀ x : 𝓞 E, p (a ⊗ₜ[F] (x : E))) (h0 : p 0)
    (hadd : ∀ y z, p y → p z → p (y + z)) (hneg : ∀ y, p y → p (-y)) {y : Fv F v ⊗[F] E} (hy : y ∈ intLoc F E v) :
    p y := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy => obtain ⟨a, ha, x, rfl⟩ := hy; exact h1 a ha x
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz
  | neg y _ hy => exact hneg y hy
theorem absFin_le_one_of_mem_intLoc {v : HeightOneSpectrum (𝓞 F)} {y : Fv F v ⊗[F] E} (hy : y ∈ intLoc F E v) :
    absFin F v y ≤ 1 :=
  intLoc_induction (p := fun y => absFin F v y ≤ 1)
    (fun a ha x => (absFin_tmul_le F v a x).trans (by exact_mod_cast Valued.toNormedField.norm_le_one_iff.2 ha))
    (by simp) (fun y z hy hz => (absFin_add_le F v y z).trans (max_le hy hz))
    (fun y hy => by rwa [absFin_neg]) hy
variable (F) in

def latLoc (L : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) :
    Submodule (intLoc F E v) (Fin n → Fv F v ⊗[F] E) where
  carrier := AddSubgroup.closure {y | ∃ a ∈ v.adicCompletionIntegers F, ∃ x ∈ L, y = fun i => a ⊗ₜ[F] x i}
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := by
    rintro ⟨c, hc⟩ y hy
    change c • y ∈ AddSubgroup.closure _
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨b, hb, x', hx', rfl⟩ := hz
      refine intLoc_induction (p := fun c => c • (fun i => b ⊗ₜ[F] x' i) ∈ AddSubgroup.closure _) (fun a ha x => ?_)
        (by rw [zero_smul]; exact zero_mem _) (fun _ _ h h' => by rw [add_smul]; exact add_mem h h')
        (fun _ h => by rw [neg_smul]; exact neg_mem h) hc
      refine AddSubgroup.subset_closure ⟨a * b, mul_mem ha hb, x • x', L.smul_mem x hx', funext fun i => ?_⟩
      exact Algebra.TensorProduct.tmul_mul_tmul a b (x : E) (x' i)
    | zero => rw [smul_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [smul_add]; exact add_mem h h'
    | neg _ _ h => rw [smul_neg]; exact neg_mem h
omit [NumberField E] in
theorem tmul_mem_latLoc {L : Submodule (𝓞 E) (Fin n → E)} {v : HeightOneSpectrum (𝓞 F)} {a : Fv F v}
    (ha : a ∈ v.adicCompletionIntegers F) {x : Fin n → E} (hx : x ∈ L) :
    (fun i => a ⊗ₜ[F] x i) ∈ latLoc F L v := AddSubgroup.subset_closure ⟨a, ha, x, hx, rfl⟩
omit [NumberField E] in
theorem latLoc_induction {L : Submodule (𝓞 E) (Fin n → E)} {v : HeightOneSpectrum (𝓞 F)}
    {p : (Fin n → Fv F v ⊗[F] E) → Prop}
    (h1 : ∀ a ∈ v.adicCompletionIntegers F, ∀ x ∈ L, p (fun i => a ⊗ₜ[F] x i)) (h0 : p 0)
    (hadd : ∀ y z, p y → p z → p (y + z)) (hneg : ∀ y, p y → p (-y)) {y : Fin n → Fv F v ⊗[F] E}
    (hy : y ∈ latLoc F L v) : p y := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy => obtain ⟨a, ha, x, hx, rfl⟩ := hy; exact h1 a ha x hx
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz
  | neg y _ hy => exact hneg y hy
variable (E n) in

abbrev stdLattice : Submodule (𝓞 E) (Fin n → E) := Formalism.UG.stdLat (𝓞 E)
omit [NumberField E] in

theorem mem_latLoc_stdLattice {v : HeightOneSpectrum (𝓞 F)} {y : Fin n → Fv F v ⊗[F] E} :
    y ∈ latLoc F (stdLattice E n) v ↔ ∀ i, y i ∈ intLoc F E v := by
  constructor
  · refine latLoc_induction (p := fun y => ∀ i, y i ∈ intLoc F E v) (fun a ha x hx i => ?_) (fun _ => zero_mem _)
      (fun y z hy hz i => add_mem (hy i) (hz i)) (fun y hy i => neg_mem (hy i))
    obtain ⟨r, hr⟩ := hx i trivial
    change a ⊗ₜ[F] x i ∈ _
    rw [← hr]
    exact tmul_mem_intLoc ha r
  · intro h
    rw [← Finset.univ_sum_single y]
    refine sum_mem fun i _ => ?_
    have h1 : (Pi.single i 1 : Fin n → E) ∈ stdLattice E n := fun j _ => ⟨Pi.single (M := fun _ => 𝓞 E) i 1 j, by
      by_cases e : j = i
      · subst e; simp
      · simp [e]⟩
    have h2 := (latLoc F (stdLattice E n) v).smul_mem ⟨y i, h i⟩ (tmul_mem_latLoc (one_mem _) h1)
    convert h2 using 1
    funext j
    change _ = y i * ((1 : Fv F v) ⊗ₜ[F] (Pi.single i 1 : Fin n → E) j)
    by_cases e : j = i
    · subst e; simp [← Algebra.TensorProduct.one_def]
    · simp [e]
def vecLoc (v : HeightOneSpectrum (𝓞 F)) (y : Fin n → Af F ⊗[F] E) : Fin n → Fv F v ⊗[F] E :=
  fun i => Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v) (AlgHom.id F E) (y i)
end Lattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Dual
omit [NumberField E]
def hLin (R : Type) [CommRing R] [Algebra F R] (y x : Fin n → R ⊗[F] E) : R ⊗[F] E := hR R σ J x y
omit [NumberField F] in
theorem hLin_add_left (R : Type) [CommRing R] [Algebra F R] (y y' x : Fin n → R ⊗[F] E) :
    hLin σ J R (y + y') x = hLin σ J R y x + hLin σ J R y' x := by
  simp [hLin, hR, hform, mul_add, Finset.sum_add_distrib]
omit [NumberField F] in
theorem hLin_smul_left (R : Type) [CommRing R] [Algebra F R] (c : R ⊗[F] E) (y x : Fin n → R ⊗[F] E) :
    hLin σ J R (c • y) x = c * hLin σ J R y x := by
  simp only [hLin, hR, hform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
def dualLoc (L : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) :
    Submodule (intLoc F E v) (Fin n → Fv F v ⊗[F] E) where
  carrier := {y | ∀ x ∈ latLoc F L v, hLin σ J (Fv F v) y x ∈ intLoc F E v}
  zero_mem' := fun x _ => by simp [hLin, hR, hform]
  add_mem' := fun hy hy' x hx => by rw [hLin_add_left]; exact add_mem (hy x hx) (hy' x hx)
  smul_mem' := fun c y hy x hx => by
    change hLin σ J _ (c.1 • y) x ∈ _
    rw [hLin_smul_left]; exact mul_mem c.2 (hy x hx)
def IsSelfDualAt (L : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  latLoc F L v = dualLoc σ J L v
end Dual
section Level
omit [NumberField E]
def stabLoc (L : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) : Subgroup (GLoc σ J v) :=
  (stabGL (latLoc F L v)).comap (matHom _ σ J)
def levelOpen (L : Submodule (𝓞 E) (Fin n → E)) : Subgroup (GAd σ J) := ⨅ v, (stabLoc σ J L v).comap (proj σ J v)
def levelOff (L : Submodule (𝓞 E) (Fin n → E)) (S : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup (GAd σ J) :=
  finAwayPts σ J S ⊓ ⨅ v, ⨅ (_ : v ∉ S), (stabLoc σ J L v).comap (proj σ J v)
def levelFin (L : Submodule (𝓞 E) (Fin n → E)) : Subgroup (GAd σ J) := levelOff σ J L ∅
def levelOffFin (L : Submodule (𝓞 E) (Fin n → E)) (S : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup (GFin σ J) :=
  (levelOff σ J L S).comap (ofFin σ J)
def stabArch (w : InfinitePlace F) (b : GL (Fin n) (w.Completion ⊗[F] E)) : Subgroup (GArch σ J w) :=
  (UJ (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR _ σ) 1).comap ((MulAut.conj b⁻¹).toMonoidHom.comp (matHom _ σ J))
def levelAll (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) : Subgroup (GAd σ J) :=
  levelOpen σ J L ⊓ ⨅ w, (stabArch σ J w (bc (compInf F E w) a)).comap (projArch σ J w)
def IsLatticeFrame (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)) (y : Fin n → Fv F v ⊗[F] E),
    (∀ i, y i ∈ intLoc F E v) ↔ (bc (compFin F E v) a).1 *ᵥ y ∈ latLoc F L v
def IsMajorantFrame (a : GL (Fin n) (AF F ⊗[F] E)) : Prop :=
  ∀ w : InfinitePlace F, ∃ ε : Fin n → Bool,
    cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR _ σ) (bc (compInf F E w) a).1 * JR w.Completion J * (bc (compInf F E w) a).1 =
      Matrix.diagonal fun i => if ε i then 1 else -1
variable {σ J} {L : Submodule (𝓞 E) (Fin n → E)} {S : Finset (HeightOneSpectrum (𝓞 F))}
end Level
section Height
def height (g : GAd σ J) : ℝ≥0 := heightGL F (matHom _ σ J g)
def heightIn (a : GL (Fin n) (AF F ⊗[F] E)) (g : GAd σ J) : ℝ≥0 := heightGL F (a⁻¹ * matHom _ σ J g * a)
end Height
section Moderate
def IsModerate {G X : Type*} [Norm X] (ht : G → ℝ≥0) (f : G → X) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ g, ‖f g‖ ≤ C * (ht g : ℝ) ^ N
def ModerateGrowth {X : Type*} [Norm X] (f : GAd σ J → X) : Prop := IsModerate (height σ J) f
def ModerateGrowth₂ {X : Type*} [Norm X] {n' : ℕ} (J' : Matrix (Fin n') (Fin n') E) (f : GAd σ J × GAd σ J' → X) :
    Prop := IsModerate (fun p => height σ J p.1 * height σ J' p.2) f
variable {σ J}
end Moderate
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
def frameLat {E : Type} [Field E] [NumberField E] [StarRing E] (V : HSpace E) : Submodule (𝓞 E) (Fin V.rank → E) :=
  V.L0.comap (V.frame.equivFun.symm.toLinearMap.restrictScalars (𝓞 E))
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
end Record
example : ModerateGrowth σ J fun g => (height σ J g : ℝ) := ⟨1, 1, fun g => by simp⟩
example (v : HeightOneSpectrum (𝓞 F)) : ¬ IsSelfDualAt σ (0 : Matrix (Fin 1) (Fin 1) E) (stdLattice E 1) v := by
  intro h
  letI : NontriviallyNormedField (Fv F v) := Valued.toNontriviallyNormedField (Fv F v) (WithZero (Multiplicative ℤ))
  obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := Fv F v)
  have h1 : (fun _ => a ⊗ₜ[F] (1 : E)) ∈ dualLoc σ (0 : Matrix (Fin 1) (Fin 1) E) (stdLattice E 1) v :=
    fun x _ => by simp [hLin, hR, hform, JR]
  rw [← h, mem_latLoc_stdLattice] at h1
  have h2 := absFin_le_one_of_mem_intLoc (h1 0)
  rw [absFin_tmul_one] at h2
  exact absurd (show ‖a‖ ≤ 1 from h2) (not_le.2 ha)
example (v : HeightOneSpectrum (𝓞 F)) (a : Fv F v) :
    normFin F v (Matrix.of fun _ _ : Fin 1 => a ⊗ₜ[F] (1 : E)) = ‖a‖₊ := by
  simp [normFin, absFin_tmul_one, Finset.sup_const]
end GlobalTheory.AdelicU
end


