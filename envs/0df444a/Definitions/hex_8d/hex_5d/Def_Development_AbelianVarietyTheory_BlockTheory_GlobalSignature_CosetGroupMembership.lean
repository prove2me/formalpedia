-- Prove2me | Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CosetGroupMembership
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CosetGroupMembership
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:21:32.387657+00:00
-- url     : https://prove2.me/theorems/8d5df1ad-3011-5564-99d7-e8668bc9e255
-- title:
--   Coset Group Membership
-- statement:
--   Definitions and structural lemmas for Coset Group Membership, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/CosetGroupMembership.lean

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.CosetGroupMembership
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
def cosetGrp {G : Type} [Group G] (Γ K : Subgroup G) (y : G) : Subgroup G :=
  Γ ⊓ K.map (MulAut.conj y).toMonoidHom
def CosetSum {G : Type} [Group G] (Γ K : Subgroup G) (m : ℝ) : Prop :=
  Finite (ClassSet Γ K) ∧
  (∀ y : G, Finite (cosetGrp Γ K y)) ∧
  ∀ (ι : Type) [Fintype ι] (y : ι → G),
    Function.Bijective (fun i => (DoubleCoset.mk Γ K (y i) : ClassSet Γ K)) →
    ∑ i, ((Nat.card (cosetGrp Γ K (y i)) : ℕ) : ℝ)⁻¹ = m
section Obj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def stabHat (hc : CMData F E) (S : HSpace E) (N : Submodule (𝓞 E) S.V) : Subgroup (UAf hc S) :=
  (stabGL (hatL (F := F) (crdLat S N))).subgroupOf (UAf hc S)
def rat0 {R : Ranks} (sp : Spaces R F E) : Subgroup (UPts sp.cm.sig sp.gram0 (Af F)) :=
  (ratPts sp.cm.sig sp.gram0 (Af F)).subgroupOf (UPts sp.cm.sig sp.gram0 (Af F))
def stabHat0 {R : Ranks} (sp : Spaces R F E) (N : Submodule (𝓞 E) (sp.X 0).V) :
    Subgroup (UPts sp.cm.sig sp.gram0 (Af F)) :=
  (stabGL (hatL (F := F) (sp.crdLat0 N))).subgroupOf (UPts sp.cm.sig sp.gram0 (Af F))
end Obj
def GeneralForm : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : CMData F E) (S : HSpace E), S.SigOK → S.IsPosDef →
    ∀ N : Submodule (𝓞 E) S.V, Submodule.IsLattice E N → Formalism.HermitianLatticesTheory.IsUnimodular S.hT N →
      CosetSum (UFin hc S) (stabHat hc S N) (Formalism.HermitianLatticesTheory.mass S.hT N)
def ColumnForm (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ N : Submodule (𝓞 D.host.E) (D.sp.X 0).V, Submodule.IsLattice D.host.E N →
    Formalism.HermitianLatticesTheory.IsUnimodular (D.sp.X 0).hT N →
      CosetSum (rat0 D.sp) (stabHat0 D.sp N) (Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT N)
def MassAsCosetSum : Prop := GeneralForm ∧ ∀ D : D7, ColumnForm D
def ClassDictionary : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : CMData F E) (S : HSpace E), S.SigOK → S.IsPosDef →
    ∀ N : Submodule (𝓞 E) S.V, Submodule.IsLattice E N → Formalism.HermitianLatticesTheory.IsUnimodular S.hT N →
      (∀ y : UAf hc S, ∃! L : Submodule (𝓞 E) S.V, Submodule.IsLattice E L ∧
        Carries (F := F) (y : GL (Fin S.rank) (E ⊗[F] Af F)) (crdLat S N) (crdLat S L)) ∧
      (∀ L : Submodule (𝓞 E) S.V, Submodule.IsLattice E L →
        ((L ∈ Formalism.HermitianLatticesTheory.genus S.hT N ↔ ∃ y : UAf hc S,
          Carries (F := F) (y : GL (Fin S.rank) (E ⊗[F] Af F)) (crdLat S N) (crdLat S L)) ∧
        (L ∈ Formalism.HermitianLatticesTheory.genus S.hT N ↔ Formalism.HermitianLatticesTheory.IsUnimodular S.hT L))) ∧
      (∀ (y y' : UAf hc S) (L L' : Submodule (𝓞 E) S.V), Submodule.IsLattice E L →
        Submodule.IsLattice E L' →
        Carries (F := F) (y : GL (Fin S.rank) (E ⊗[F] Af F)) (crdLat S N) (crdLat S L) →
        Carries (F := F) (y' : GL (Fin S.rank) (E ⊗[F] Af F)) (crdLat S N) (crdLat S L') →
        ((DoubleCoset.mk (UFin hc S) (stabHat hc S N) y = DoubleCoset.mk (UFin hc S) (stabHat hc S N) y') ↔
          ∃ g ∈ Formalism.HermitianLatticesTheory.isom S.hT, Formalism.HermitianLatticesTheory.gmap g L = L')) ∧
      (∀ (y : UAf hc S) (L : Submodule (𝓞 E) S.V), Submodule.IsLattice E L →
        Carries (F := F) (y : GL (Fin S.rank) (E ⊗[F] Af F)) (crdLat S N) (crdLat S L) →
        ∀ γ : GL (Fin S.rank) E, γ ∈ UF hc S →
          (bc (inclE (F := F) (Af F)) γ ∈ (cosetGrp (UFin hc S) (stabHat hc S N) y).map (UAf hc S).subtype ↔
            γ ∈ stabGL (crdLat S L)))
end GlobalTheory.IndefiniteRowSideFullHecke.CosetGroupMembership
end


