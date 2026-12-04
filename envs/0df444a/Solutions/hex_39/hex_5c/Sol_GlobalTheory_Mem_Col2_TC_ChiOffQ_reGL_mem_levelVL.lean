-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChiOffQ.reGL_mem_levelVL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:22:06.493497+00:00
-- url     : https://prove2.me/submissions/e40d278f-ebd2-4e9c-8d69-33213f009be6

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChiOffQ
open Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.TC.ChiOffQ
theorem _root_.solution {a b : ℕ} (h : a = b) (σ : E →ₐ[F] E) (J : Matrix (Fin a) (Fin a) E)
    (J' : Matrix (Fin b) (Fin b) E) (hJ : ∀ x y, J' x y = J (Fin.cast h.symm x) (Fin.cast h.symm y))
    (v : HeightOneSpectrum (𝓞 F)) (L : Submodule (𝓞 E) (Fin a → E))
    (g : GL (Fin a) (E ⊗[F] v.adicCompletion F)) (hg : g ∈ levelVL σ J v L) :
    reGL h _ g ∈ levelVL σ J' v (reL h L) := by
  subst h
  have e1 : J' = J := by ext x y; exact hJ x y
  have e2 : reGL (rfl : a = a) (E ⊗[F] v.adicCompletion F) g = g := by apply Units.ext; ext x y; rfl
  have e3 : reL (rfl : a = a) L = L := by
    have : ((reV (rfl : a = a) E : (Fin a → E) →ₗ[E] (Fin a → E)).restrictScalars (𝓞 E)) = LinearMap.id := by
      ext x i; rfl
    rw [reL, this, Submodule.map_id]
  rw [e1, e2, e3]; exact hg
end GlobalTheory.Mem.Col2.TC.ChiOffQ
