-- Prove2me | Definitions.hex_59.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsOfLatticeExtension
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsOfLatticeExtension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:54:38.66906+00:00
-- url     : https://prove2.me/theorems/59da340f-003a-5f5e-a3ca-f3e67ea5e2ec
-- title:
--   Forms Of Lattice Extension
-- statement:
--   Definitions and structural lemmas for Forms Of Lattice Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsOfLatticeExtension.lean

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism.L2.GlobalTheoryTheory.LocalLatticeBases (frameTranslate)
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
end Gen
section Tied
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
def StabCompS (Tf : FormsTiedSym D u Ch chOf) : Prop :=
  ∀ φ ∈ (D.fm u).Fi D.R.m, ∀ c (γ : GL (Fin (D.R.N D.R.m - 1)) D.host.E), γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramP D) →
    ∀ κ : Tf.clsP.lev.U,
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ * (Tf.clsP.y c).1 * κ.1 = (Tf.clsP.y c).1 →
      ∀ y y' : FrP D, IsTr (atInf (embT D) (γ : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)) y' y →
        Tf.valP.eW (Pt D u φ) c y = (Tf.clsP.lev.chi κ : ℂ) * Tf.valP.eW (Pt D u φ) c y'
end Tied
section Ext
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
def ExtLevS (Tf : FormsTiedSym D u Ch chOf) : Prop :=
  (∀ γ : GL (Fin (D.R.N D.R.m - 1)) D.host.E, γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramP D) →
    ∃ Γ : GL (Fin (D.R.N D.R.m)) D.host.E, Γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl) ∧
      IsExt D Tf.til.z0 (RingHom.id D.host.E) (γ : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
        (Γ : Matrix (Fin (D.R.N D.R.m)) (Fin (D.R.N D.R.m)) D.host.E)) ∧
  (∀ κ : Tf.clsP.lev.U, ∃ G : (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U,
    IsExt D Tf.til.z0 (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) κ.1.1 G.1.1 ∧
    (((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.chi G : ℂˣ) : ℂ) = ((Tf.clsP.lev.chi κ : ℂˣ) : ℂ))
end Ext
section ExtU
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end ExtU
section Inv
open Formalism.MainNotions.product_first_zeroth_parts TensorProduct
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end Inv
section Main
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end Main
section ExtUA
open Formalism.MainNotions.product_first_zeroth_parts TensorProduct
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end ExtUA
section ExtOff
open Formalism.MainNotions.product_first_zeroth_parts TensorProduct
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end ExtOff
section Close
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
def ExtLevK (Tf : FormsTiedSym D u Ch chOf) : Prop :=
  ∀ κ : Tf.clsP.lev.U, ∃ G : (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U,
    IsExt D Tf.til.z0 (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) κ.1.1 G.1.1 ∧
    (((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.chi G : ℂˣ) : ℂ) = ((Tf.clsP.lev.chi κ : ℂˣ) : ℂ)
open TensorProduct
def ExtLevL (Tf : FormsTiedSym D u Ch chOf) : Prop :=
  ∀ (κ : Tf.clsP.lev.U) (G : GL (Fin (D.R.N D.R.m)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)),
    IsExt D Tf.til.z0 (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) κ.1.1 G.1 →
    G ∈ UPts (sigD D) (gramN D D.R.m le_rfl) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) →
    (∀ v, bc (prV (E := D.host.E) v) G ∈ (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.Uloc v) ∧
    ∀ hG : G ∈ (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U,
      (((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.chi ⟨G, hG⟩ : ℂˣ) : ℂ) = ((Tf.clsP.lev.chi κ : ℂˣ) : ℂ)
end Close
end Formalism.L2.GlobalTheoryTheory.Br


