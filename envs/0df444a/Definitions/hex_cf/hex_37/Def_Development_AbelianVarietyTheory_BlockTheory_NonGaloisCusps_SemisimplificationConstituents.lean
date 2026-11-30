-- Prove2me | Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:01:17.039677+00:00
-- url     : https://prove2.me/theorems/cf37c689-2fdb-4a90-b3ec-8e56b7079b93
-- title:
--   Semisimplification Constituents
-- statement:
--   Definitions and structural lemmas for Semisimplification Constituents, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SemisimplificationConstituents.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
section Rep
variable {k : Type} [Field k] {Γ : Type} [Group Γ]
def IsSemisimplificationOf {W V : Type} [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
    (s : Representation k Γ W) (ρ : Representation k Γ V) : Prop :=
  IsSS s ∧ ∃ (m : ℕ) (Ws : Fin m → Submodule k W) (e : W ≃ₗ[k] V),
    (∀ j, Stable s (Ws j)) ∧ DirectSum.IsInternal Ws ∧
    ∀ j g, ∀ v ∈ Ws j, ρ g (e v) - e (s g v) ∈ (⨆ j' ∈ Set.Iio j, Ws j').map (e : W →ₗ[k] V)
def IsIrred {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k Γ V) : Prop :=
  (⊤ : Submodule k V) ≠ ⊥ ∧ ∀ U : Submodule k V, Stable ρ U → U = ⊥ ∨ U = ⊤
def blockSum {r t : ℕ} (ρ : Γ →* Matrix (Fin r) (Fin r) k) (χ : Fin t → (Γ →* kˣ)) :
    Representation k Γ ((Fin r → k) × (Fin t → k)) where
  toFun g := LinearMap.prodMap (matRep ρ g)
    (LinearMap.pi fun c => ((χ c g : kˣ) : k) • (LinearMap.proj c : (Fin t → k) →ₗ[k] k))
  map_one' := by
    refine LinearMap.ext fun u => Prod.ext ?_ (funext fun c => ?_) <;> simp
  map_mul' g h := by
    refine LinearMap.ext fun u => Prod.ext ?_ (funext fun c => ?_) <;> simp [mul_assoc]
end Rep
section Loc
variable (D : D7) (i : D.nd.Loc)
abbrev RepFam : Type := D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))
def matAlong {a : ℕ} {L : Type} [Field L] (f : D.nd.O i →+* L) (ρ : GE D.nd →* GL (Fin a) (D.nd.O i)) :
    GE D.nd →* Matrix (Fin a) (Fin a) L :=
  mapM f ((Units.coeHom _).comp ρ)
def chiAlong {L : Type} [Field L] (f : D.nd.O i →+* L) (c : Fin D.R.t) : GE D.nd →* Lˣ :=
  (Units.map f.toMonoidHom).comp (D.nd.chi i ((c : ℕ) + 1))
def redK {a : ℕ} (ρ : GE D.nd →* GL (Fin a) (D.nd.O i)) :
    Representation (kk D.nd i) (GE D.nd) (Fin a → kk D.nd i) :=
  matRep (matAlong D i (IsLocalRing.residue (D.nd.O i)) ρ)
def Realised : Prop := ∃ r : RepFam D i, GoodR D.nd i r
def ConstituentsAbsIrrDistinct : Prop :=
  ∀ r : RepFam D i, GoodR D.nd i r → ∀ x, AbsIrrDistinct (repK D.nd i r x)
def ResidualCommon : Prop :=
  ∃ s : Representation (kk D.nd i) (GE D.nd) (Fin D.R.nV → kk D.nd i),
    ∀ r : RepFam D i, GoodR D.nd i r → ∀ x, IsSemisimplificationOf s (redK D i (r x))
def ConstituentsAt : Prop := Realised D i ∧ ConstituentsAbsIrrDistinct D i ∧ ResidualCommon D i
def GoodRowPoint (x₀ : D.nd.X i) : Prop :=
  ∃ (σ : D.what₂.FT) (P : D.naut.AV i),
    D.nd.goodRow σ ∧ thetaOf D.nd D.naut i σ P ∧ D.naut.ptV i P = some x₀
def OffBlock (r₀ : GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)) (ρ : GE D.nd →* GL (Fin D.R.r) (D.nd.O i)) : Prop :=
  Continuous (fun g => ((ρ g : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i))) ∧
  ∃ e : (Fin D.R.nV → KK D.nd i) ≃ₗ[KK D.nd i] ((Fin D.R.r → KK D.nd i) × (Fin D.R.t → KK D.nd i)),
    ∀ g u, e (matRep (matAlong D i (toK D.nd i) r₀) g u) =
      blockSum (matAlong D i (toK D.nd i) ρ) (chiAlong D i (toK D.nd i)) g (e u)
def residualBlockSum (ρ : GE D.nd →* GL (Fin D.R.r) (D.nd.O i)) :
    Representation (kk D.nd i) (GE D.nd) ((Fin D.R.r → kk D.nd i) × (Fin D.R.t → kk D.nd i)) :=
  blockSum (matAlong D i (IsLocalRing.residue (D.nd.O i)) ρ)
    (chiAlong D i (IsLocalRing.residue (D.nd.O i)))
def ResidualShape (r : RepFam D i) (ρ : GE D.nd →* GL (Fin D.R.r) (D.nd.O i)) : Prop :=
  (∀ x, IsSemisimplificationOf (residualBlockSum D i ρ) (redK D i (r x))) ∧
    IsIrred (redK D i ρ) ∧ 1 < D.R.r
def ResidualShapeAt : Prop :=
  ∀ r : RepFam D i, GoodR D.nd i r → ∀ x₀, GoodRowPoint D i x₀ →
    (∃ ρ, OffBlock D i (r x₀) ρ) ∧ ∀ ρ, OffBlock D i (r x₀) ρ → ResidualShape D i r ρ
end Loc
def TypeHypothesis (D : D7) : Prop := 100 ≤ D.R.r ∧ ∀ k, 2 * D.R.r ≤ D.host.g k
def Constituents_at (D : D7) : Prop := ∀ i, ConstituentsAt D i
def ResidualShape_at (D : D7) : Prop := TypeHypothesis D → ∀ i, ResidualShapeAt D i
def ConstituentsAndShape_at (D : D7) : Prop := Constituents_at D ∧ ResidualShape_at D
def ConstituentsAndShapeF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ConstituentsAndShape_at (Fm.D x i)
def ConstituentsAndShape (𝒞 : FamClass) : Prop :=
  Closed 𝒞 (fun Fm _ => ConstituentsAndShapeF Fm)
end GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents
end


