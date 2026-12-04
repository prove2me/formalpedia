-- Prove2me | Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T08:20:34.739524+00:00
-- url     : https://prove2.me/theorems/a9a12c72-b5ea-5ac2-bce9-96453f0f24c0
-- title:
--   Type Idempotent Coeff Across Layers
-- statement:
--   Definitions and structural lemmas for Type Idempotent Coeff Across Layers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeIdempotentCoeffAcrossLayers.lean

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaOfOfIsCharLab
import Definitions.hex_80.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsRest
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacter
import Definitions.hex_93.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaData
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZOfCoeffMem
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_10.hex_72.Thm_GlobalTheory_Mem_GaloisStage_f_pos
import Theorems.hex_2c.hex_a9.Thm_GlobalTheory_Mem_Pre_g_split
import Theorems.hex_c6.hex_62.Thm_GlobalTheory_Mem_TypePl_below_bijective
import Theorems.hex_c2.hex_e5.Thm_GlobalTheory_Mem_TypePl_card_placesOver
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.Mem.TypePl NumberField IsDedekindDomain Polynomial
section Types
variable {R : Ranks} {H : Host R}
local instance factType (H : Host R) (k : Fin 2) : Fact (H.g k).Prime := ⟨H.g_prime k⟩
def omLab (W : Omg H) (k : Fin 2) : (ZMod (H.g k))ˣ := charLab (labDat (H.g k)) (W.om k)
structure TypesTrue {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N} (T : NTypes A) (P : PiBar H) (W : Omg H) : Prop where
  pl : ∀ k v, P.Div k (A.plGw k v)
  teich : ∀ k, T.teichC k = (labDat (H.g k)).teich
  chi : ∀ k v j, N.chiT k v j = omLab W k ^ (2 * (j.1 + 1))
  ser : ∀ k p, T.eSer k p = eSerC (labDat (H.g k)) R.r p
variable {what₂ rows' : Rows.Data R} {N : NData R H what₂} {N' : NData R H rows'}
def plF (A : NAut N) (k : Fin 2) : N.PlG k ≃ placesOver H.F (H.g k) :=
  Equiv.ofBijective _ (below_bijective (H.g_prime k) (N.g_split k) (N.card_PlG k) (A.plGw k) (A.plGw_over k)
    (A.plGw_inj k) (A.plGw_nconj k))
def plEquiv (A : NAut N) (A' : NAut N') (k : Fin 2) : N.PlG k ≃ N'.PlG k := (plF A k).trans (plF A' k).symm
def grpEquiv (A : NAut N) (A' : NAut N') : G0g N ≃* G0g N' where
  toFun g kv := g ⟨kv.1, (plEquiv A A' kv.1).symm kv.2⟩
  invFun g kv := g ⟨kv.1, plEquiv A A' kv.1 kv.2⟩
  left_inv g := funext fun kv => by
    show g ⟨kv.1, (plEquiv A A' kv.1).symm (plEquiv A A' kv.1 kv.2)⟩ = g ⟨kv.1, kv.2⟩
    rw [Equiv.symm_apply_apply]
  right_inv g := funext fun kv => by
    show g ⟨kv.1, plEquiv A A' kv.1 ((plEquiv A A' kv.1).symm kv.2)⟩ = g ⟨kv.1, kv.2⟩
    rw [Equiv.apply_symm_apply]
  map_mul' _ _ := rfl
namespace TypesTrue
variable {A : NAut N} {A' : NAut N'} {T : NTypes A} {T' : NTypes A'} {P : PiBar H} {W : Omg H}
end TypesTrue
end Types
section Build
variable {R : Ranks} {H : Host R} {what₂ rows' : Rows.Data R} {N : NData R H what₂} {N' : NData R H rows'}
  {A : NAut N} {A' : NAut N'}
attribute [local instance] factType
set_option synthInstance.maxHeartbeats 400000 in

def retype [IsEmpty N.Loc] (T : NTypes A) (hl : ∀ k w (p : A.LP w), A.items₂ k w p = (X - 1) ^ A.lpDim p)
    (hi : ∀ w (p : A.LP w) σ, A.inePol p σ = (X - 1) ^ A.lpDim p) (L : ∀ k, LabelDatum (H.g k))
    (ω : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g N)) →ₐ[ℂ] ℂ) : NTypes A :=
  { T with
    teichC := fun k => (L k).teich
    teichC_inj := fun k => (L k).teich_inj
    inertiaCharpoly_type := fun k v p _ => by
      rw [hi, hl, GaloisStage.rootsBar_unip, Multiset.map_replicate, Multiset.prod_replicate, map_one, C_1]
    chiT_tg := fun i => isEmptyElim i
    cenAmb := fun _ => (Algebra.ofId ℂ _).comp ω
    cenMt := fun _ _ => (Algebra.ofId ℂ _).comp ω }
end Build
section PiLocalization₂
attribute [local instance] factType
def GrpTrue {B : Base} {C : Cols B} {W : RowsRest B C} (N : NStage B C W) (f : Fr B.toPre) : Prop :=
  TypesTrue N.ntypes f.P f.W
namespace GrpTrue
variable {B : Base} {C C' : Cols B} {W : RowsRest B C} {W' : RowsRest B C'} {N : NStage B C W} {N' : NStage B C' W'}
  {f : Fr B.toPre}
end GrpTrue
def trueLayer (B : Base) (C : Cols B) (W : RowsRest B C) (Om : Omg B.host)
    (ldat : ∀ (p : ℕ) [Fact p.Prime], Formalism.GaloisCohomology.LData B.host.E (AlgebraicClosure B.host.E) p)
    (h : ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 0 < e → e < B.R.t → ∀ n : ℕ,
      Formalism.GaloisCohomology.shaLen (ldat p) (e : ℤ) = (n : ℕ∞) → W.shaLen p e = (n : ℚ)) : NData B.R B.host W.what₂ :=
  let nd := emptyLayer B C W (fun k _ j => omLab Om k ^ (2 * (j.1 + 1))) ldat h
  have hc : ∀ k, Nat.card (placesOver B.host.F (B.host.g k)) = B.R.f :=
    fun k => card_placesOver (B.host.g_prime k) (nd.g_split k)
  { nd with
    PlG := fun k => placesOver B.host.F (B.host.g k)
    finPlG := fun k => Nat.card_pos_iff.1 ((hc k).symm ▸ GaloisStage.f_pos B.R) |>.2 |> @Fintype.ofFinite _
    card_PlG := fun k => (@Nat.card_eq_fintype_card _ (_)).symm.trans (hc k)
    lab := fun _ _ _ => (X - 1) ^ B.R.r
    lab_monic := fun _ _ _ => GaloisStage.monic_unip _
    chiT := fun k _ j => omLab Om k ^ (2 * (j.1 + 1)) }
structure ProvRec {B : Base} {C : Cols B} (W : RowsRest B C) (N : NStage B C W) (f : Fr B.toPre) : Prop where
  untwisted : ∀ w, W.muAt w = C.mu0
  eOp : ∀ μ, W.eOp μ = 0
  eMt : ∀ μ j, W.eMt μ j = 0
  etaJ : ∀ j w, W.etaJ j w = 0
  sha : ShaOK B.toPre W.shaLen
  loc : IsEmpty N.nd.Loc
  tw : IsEmpty N.ntw.Tw
  grp : GrpTrue N f
  plG : N.nd.PlG = fun k => ↥(placesOver B.host.F (B.host.g k))
  cen : ∃ ω : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g N.nd)) →ₐ[ℂ] ℂ,
    (∀ μ z, N.ntypes.cenAmb μ z = algebraMap ℂ _ (ω z)) ∧ ∀ μ j z, N.ntypes.cenMt μ j z = algebraMap ℂ _ (ω z)
end PiLocalization₂
end GlobalTheory.Mem.Top
end


