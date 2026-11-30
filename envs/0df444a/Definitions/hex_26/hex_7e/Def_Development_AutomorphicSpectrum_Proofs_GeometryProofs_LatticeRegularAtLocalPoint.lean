-- Prove2me | Definitions.hex_26.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPoint
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:07:36.950691+00:00
-- url     : https://prove2.me/theorems/267e23c0-8eda-5b49-bbc6-6f8a73bbff1f
-- title:
--   Lattice Regular At Local Point
-- statement:
--   Definitions and structural lemmas for Lattice Regular At Local Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeRegularAtLocalPoint.lean

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Theorems.hex_cb.hex_19.Thm_CoverDenseAlt_val_add
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_01.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_extends_iff
import Theorems.hex_b9.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_lat_iff
import Theorems.hex_79.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_base
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.RootHt.LieFun
open GlobalTheory.CompanionTheory.Ar.LieTangent
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {E : Type} [AddCommGroup E] [Module Ω E]
def Stalk (M : LieModel G ξ E) (p : Cpt ξ) : Type := M.lat p
instance (M : LieModel G ξ E) (p : Cpt ξ) : AddCommGroup (Stalk M p) :=
  inferInstanceAs (AddCommGroup (M.lat p))
instance Stalk.module (M : LieModel G ξ E) (p : Cpt ξ) : Module (X.presheaf.stalk p.1) (Stalk M p) :=
  Module.compHom (M.lat p) (genMap ξ p).rangeRestrict
def Stalk.val {M : LieModel G ξ E} {p : Cpt ξ} (e : Stalk M p) : E := Subtype.val (p := (· ∈ M.lat p)) e
theorem Stalk.mem {M : LieModel G ξ E} {p : Cpt ξ} (e : Stalk M p) : e.val ∈ M.lat p := Subtype.property e
theorem Stalk.ext {M : LieModel G ξ E} {p : Cpt ξ} {e e' : Stalk M p} (h : e.val = e'.val) : e = e' :=
  Subtype.ext h
@[simp] theorem Stalk.val_add {M : LieModel G ξ E} {p : Cpt ξ} (e e' : Stalk M p) :
    (e + e').val = e.val + e'.val := rfl
@[simp] theorem Stalk.val_smul {M : LieModel G ξ E} {p : Cpt ξ} (s : X.presheaf.stalk p.1) (e : Stalk M p) :
    (s • e).val = genMap ξ p s • e.val := rfl
def Stalk.tan {M : LieModel G ξ E} {p : Cpt ξ} (e : Stalk M p) :
    epsAt (R := X.presheaf.stalk p.1) (X.fromSpecStalk p.1) ⟶ G :=
  ((M.mem_lat_iff p e.val).1 e.mem).choose
theorem Stalk.tan_spec {M : LieModel G ξ E} {p : Cpt ξ} (e : Stalk M p) : M.Extends p e.val e.tan :=
  ((M.mem_lat_iff p e.val).1 e.mem).choose_spec
def stalkLie (hξ : IsCptGen ξ) (M : LieModel G ξ E) (p : Cpt ξ) :
    LieModel (R := X.presheaf.stalk p.1) G (X.fromSpecStalk p.1) (Stalk M p) where
  pt e := e.tan
  tan e := e.tan_spec.1
  inj e e' h := by
    refine Stalk.ext (M.inj ?_)
    have a := ((M.extends_iff _ _ _).1 e.tan_spec).2
    have b := ((M.extends_iff _ _ _).1 e'.tan_spec).2
    rw [a, b]
    exact congrArg _ h
  onto v hv := by
    obtain ⟨e, he⟩ := M.onto _ (isTanAt_base (genMap ξ p) (spec_genMap ξ p) hv)
    have hx : M.Extends p e v := (M.extends_iff _ _ _).2 ⟨hv, he⟩
    let e' : Stalk M p := ⟨e, (M.mem_lat_iff _ _).2 ⟨v, hx⟩⟩
    exact ⟨e', e'.tan_spec.unique (hξ.inj p) hx⟩
  add e e' := (e + e').tan_spec.unique (hξ.inj p) (e.tan_spec.add e'.tan_spec)
  smul c e := congrArg (fun q => q.left) ((c • e).tan_spec.unique (hξ.inj p) (e.tan_spec.smul c))
def castLie {R : Type} [CommRing R] {x y : Sp R ⟶ X} (h : x = y) {F : Type} [AddCommGroup F] [Module R F]
    (M : LieModel G x F) : LieModel G y F := h ▸ M
end GlobalTheory.CompanionTheory.Ar.RootHt.LieFun
namespace GlobalTheory.CompanionTheory.Ar.RootHt
open GlobalTheory.CompanionTheory.Ar.RootHt.LieFun GlobalTheory.CompanionTheory.Ar.LieTangent
end GlobalTheory.CompanionTheory.Ar.RootHt


