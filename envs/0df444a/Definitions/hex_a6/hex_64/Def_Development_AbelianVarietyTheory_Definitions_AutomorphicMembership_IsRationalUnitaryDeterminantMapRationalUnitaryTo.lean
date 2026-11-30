-- Prove2me | Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:51:37.673275+00:00
-- url     : https://prove2.me/theorems/a664a791-59db-4b61-a60f-e4204b6a9ee1
-- title:
--   Is Rational Unitary Determinant Map Rational Unitary To
-- statement:
--   Definitions and structural lemmas for Is Rational Unitary Determinant Map Rational Unitary To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitaryTo.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
namespace GlobalTheory.Mem.Chr
section General
variable (L : Type) [Field L] [NumberField L]
def unitIdl : Subgroup (Ideles L) where
  carrier := {a | ∀ v, Valued.v ((a : AdeleRing (𝓞 L) L).2 v) = 1}
  one_mem' := fun v => by
    show Valued.v (1 : v.adicCompletion L) = 1
    exact map_one _
  mul_mem' := fun {a b} ha hb v => by
    show Valued.v ((a : AdeleRing (𝓞 L) L).2 v * (b : AdeleRing (𝓞 L) L).2 v) = 1
    rw [map_mul, ha v, hb v, one_mul]
  inv_mem' := fun {a} ha v => by
    have h : (a : AdeleRing (𝓞 L) L).2 v * ((a⁻¹ : Ideles L) : AdeleRing (𝓞 L) L).2 v = 1 :=
      congrArg (fun z : AdeleRing (𝓞 L) L => z.2 v) a.mul_inv
    have h2 := congrArg (Valued.v : Valuation (v.adicCompletion L) _) h
    rw [map_mul, ha v, one_mul, map_one] at h2
    exact h2
def finPartI : Ideles L →* Ideles L :=
  Units.map ((MonoidHom.inr (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L)).comp
    (MonoidHom.snd (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L)))
variable {L}
def locF (F : Type) [Field F] [NumberField F] [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) : Ideles L :=
  ∏ Q ∈ aboveF (L := L) F v, localIdele L Q (atFin Q (upF F k))
def ConjPl (c : L ≃+* L) (v v' : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ x : L, v'.valuation L (c x) = v.valuation L x
structure IsConjI (c : L ≃+* L) (C : Ideles L →* Ideles L) : Prop where
  cont : Continuous C
  diag : ∀ k : Lˣ, C (diagUnits L k) = diagUnits L (Units.map (MonoidHomClass.toMonoidHom c) k)
  inf : ∀ (w : InfinitePlace L) (k : Lˣ), C (infIdele L w (atInf w k)) =
    infIdele L (w.comap (c.symm : L →+* L)) (atInf _ (Units.map (MonoidHomClass.toMonoidHom c) k))
  infRange : ∀ (w : InfinitePlace L) (y : (w.Completion)ˣ), ∃ y', C (infIdele L w y) = infIdele L (w.comap (c.symm : L →+* L)) y'
  loc : ∀ v v', ConjPl c v v' → ∀ k : Lˣ, C (localIdele L v (atFin v k)) =
    localIdele L v' (atFin v' (Units.map (MonoidHomClass.toMonoidHom c) k))
  locRange : ∀ v v', ConjPl c v v' → ∀ x, ∃ x', C (localIdele L v x) = localIdele L v' x'
  val : ∀ v v', ConjPl c v v' → ∀ a : Ideles L,
    Valued.v ((C a : AdeleRing (𝓞 L) L).2 v') = Valued.v ((a : AdeleRing (𝓞 L) L).2 v) ∧
    Valued.v ((C a : AdeleRing (𝓞 L) L).2 v' - 1) = Valued.v ((a : AdeleRing (𝓞 L) L).2 v - 1)
def TameLoc (v : HeightOneSpectrum (𝓞 L)) (θ : (v.adicCompletion L)ˣ →* ℂˣ) : Prop :=
  (∀ x, ‖((θ x : ℂˣ) : ℂ)‖ = 1) ∧
    ∀ x, IsUnitAt v x → Valued.v ((x : v.adicCompletion L) - 1) ≤ WithZero.exp (-1 : ℤ) → θ x = 1
def detSub {N : ℕ} (M : Submodule (𝓞 L) (Fin N → L)) : Submodule (𝓞 L) L :=
  Submodule.span (𝓞 L) {z | ∃ x : Fin N → Fin N → L, (∀ i, x i ∈ M) ∧ z = (Matrix.of x).det}
def ordSub (w : HeightOneSpectrum (𝓞 L)) (A : Submodule (𝓞 L) L) : ℤ :=
  sInf {n | ∃ k : Lˣ, (k : L) ∈ A ∧ ordF w k = n}
def SplitsC (L : Type) [Field L] [NumberField L] (p : ℕ) : Prop :=
  {v : HeightOneSpectrum (𝓞 L) | ((p : ℕ) : 𝓞 L) ∈ v.asIdeal}.ncard = Module.finrank ℚ L
structure CMData (F : Type) [Field F] [NumberField F] [Algebra F L] (c : L ≃ₐ[F] L) {I : Type} (φ : I → L →+* ℂ) : Prop where
  real : IsTotallyReal F
  cplx : IsTotallyComplex L
  rank : Module.finrank F L = 2
  ne : c ≠ 1
  bij : Function.Bijective fun i => InfinitePlace.mk (φ i)
end General
instance framePsiFintype (φ : Formalism.HC.Frame) : Fintype φ.Psi := Fintype.ofFinite _
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
def congG : Set (Ideles H.E) :=
  {a | a ∈ unitIdl H.E ∧ ∀ k v, OverP H (H.g k) v → Valued.v ((a : AdeleRing (𝓞 H.E) H.E).2 v - 1) < 1}
def KD : Subgroup (Ideles H.E) :=
  Subgroup.closure (congG H ∪ {a | ∃ v k, a = locF H.F v k})
abbrev DtT : Type := Ideles H.E ⧸ KD H
open Classical in

def tildeD (χ : HChar H.E) : DtT H →* ℂˣ :=
  if h : KD H ≤ (χ.1.comp (finPartI H.E)).ker then QuotientGroup.lift (KD H) (χ.1.comp (finPartI H.E)) h else 1
def muTilT (mu : Fin R.m → HChar H.E) (j : ℕ) : DtT H →* ℂˣ :=
  if h : 1 ≤ j ∧ j ≤ R.m then tildeD H (mu ⟨j - 1, by omega⟩) else 1
def UOT : Subgroup (DtT H) := (unitIdl H.E).map (QuotientGroup.mk' (KD H))
def IsRationalUnitaryDeterminantMap (f : (letI := H.cmStar; unitary H.E) →* DtT H) : Prop :=
  letI := H.cmStar
  ∀ (k : H.Eˣ) (z : unitary H.E), (z : H.E) * H.conj (k : H.E) = k → QuotientGroup.mk (diagUnits H.E k) = f z
open Classical in

def e1T : (letI := H.cmStar; unitary H.E) →* DtT H := if h : ∃ f, IsRationalUnitaryDeterminantMap H f then h.choose else 1
def relDetT (N : ℕ) (M M' : Submodule (𝓞 H.E) (Fin N → H.E)) : DtT H ⧸ UOT H :=
  QuotientGroup.mk (QuotientGroup.mk (∏ᶠ w : HeightOneSpectrum (𝓞 H.E),
    localIdele H.E w (atFin w (unif w)) ^ (ordSub w (detSub M') - ordSub w (detSub M)).toNat))
def IsTwist (S : Set ℕ) (ξ : HChar H.E) : Prop :=
  (∃ n : ℕ, 0 < n ∧ ξ.OrderDvd n) ∧ ξ.TrivOn H.F ∧ (∀ v, ξ.TameAt v) ∧
    ∀ v, ¬ ξ.UnrAt v → IsSplitPl H v ∧ (Ideal.absNorm v.asIdeal).Prime ∧
      ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 H.E) ∉ v.asIdeal ^ 2 ∧ Ideal.absNorm v.asIdeal ∉ S
structure HFrame (e : Fin R.m → R.Psi → ℚ) where
  P : PiBar H
  W : Omg H
  mu0 : Fin R.m → HChar H.E
  eta : HChar H.E
  chiPsi : HChar H.E
  del : HChar H.E
  del' : HChar H.E
  isMu0 : ∀ j, IsMu0 P W (e j) j.1 (mu0 j)
  isEta : IsEtaT H eta
  isChi : IsChiPsi H chiPsi
  isDel : IsDelta (H := H) H.pde del
  isDel' : IsDelta (H := H) H.pde' del'
structure DtPack where
  Dt : Type
  [instDt : CommGroup Dt]
  muTil : ℕ → Dt →* ℂˣ
  chiD : Dt →* ℂˣ
  UO : Subgroup Dt
  chiD_UO : ∀ x ∈ UO, chiD x = 1
  e1Dt : letI := H.cmStar; unitary H.E →* Dt
  rest_detCharacter_on_unitary_eq : letI := H.cmStar; ∀ z : unitary H.E,
    ((chiD (e1Dt z) : ℂˣ) : ℂ) = ∏ τ : R.Psi, (H.emb (τ : R.GG) (z : H.E))⁻¹
  relDet : letI := H.cmStar; ∀ N, SDLat H.E N → SDLat H.E N → Dt ⧸ UO
  relDet_self : letI := H.cmStar; ∀ N L, relDet N L L = 1
  relDet_mul : letI := H.cmStar; ∀ N L L' L'', relDet N L L' * relDet N L' L'' = relDet N L L''
  relDet_smul : letI := H.cmStar; ∀ N (L L' : SDLat H.E N) (γ : Matrix.unitaryGroup (Fin N) H.E),
    L'.1 = SDLat.smulLat (γ : Matrix (Fin N) (Fin N) H.E) L.1 → relDet N L L' =
      QuotientGroup.mk (e1Dt ⟨(γ : Matrix (Fin N) (Fin N) H.E).det, Matrix.det_of_mem_unitary γ.2⟩)
section API
variable {L : Type} [Field L] [NumberField L]
theorem ordF_unif_self (w : HeightOneSpectrum (𝓞 L)) : ordF w (unif w) = 1 := by
  have h : Valued.v (((unif w : Lˣ) : L) : w.adicCompletion L) = WithZero.exp (-1 : ℤ) := unif_spec w
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h
  simp [ordF, h]
theorem ordSub_span_singleton (w : HeightOneSpectrum (𝓞 L)) (u : Lˣ) :
    ordSub w (Submodule.span (𝓞 L) {(u : L)}) = ordF w u := by
  refine IsLeast.csInf_eq ⟨⟨u, Submodule.mem_span_singleton_self _, rfl⟩, ?_⟩
  rintro n ⟨k, hk, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hk
  have hk0 : w.valuation L (k : L) ≠ 0 := by simp
  have hu0 : w.valuation L (u : L) ≠ 0 := by simp
  have hle : w.valuation L (k : L) ≤ w.valuation L (u : L) := by
    rw [← ha, Algebra.smul_def, map_mul]
    exact mul_le_of_le_one_left' (w.valuation_le_one a)
  unfold ordF
  exact neg_le_neg ((WithZero.log_le_log hk0 hu0).2 hle)
example (w : HeightOneSpectrum (𝓞 L)) : ordSub w (Submodule.span (𝓞 L) {((unif w : Lˣ) : L)}) = 1 := by
  rw [ordSub_span_singleton, ordF_unif_self]
end API
section Inhabitant
instance negTwoFact : Fact (∀ r : ℚ, r ^ 2 ≠ -2 + 0 * r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
abbrev NegTwoField : Type := QuadraticAlgebra ℚ (-2) 0
instance negTwoNumberField : NumberField NegTwoField := NumberField.of_module_finite ℚ _
def negTwoConj : NegTwoField ≃ₐ[ℚ] NegTwoField :=
  AlgEquiv.ofRingEquiv (f := (starRingAut : RingAut NegTwoField)) fun x => by
    show star (algebraMap ℚ NegTwoField x) = _
    ext <;> simp
end Inhabitant
attribute [local instance] DtPack.instDt in

example (X : DtPack H) : letI := H.cmStar;
    ((X.chiD (X.e1Dt (-1)) : ℂˣ) : ℂ) = (-1) ^ Fintype.card (R.Psi) := by
  letI := H.cmStar
  rw [X.rest_detCharacter_on_unitary_eq]
  have e : ((-1 : unitary H.E) : H.E) = -1 := rfl
  simp [e]
end GlobalTheory.Mem.Chr


