-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.OfTwo.iota_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:42:50.448166+00:00
-- url     : https://prove2.me/submissions/0771dcd9-734c-48ba-ace7-c3cece4c9dfa

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
import Definitions.hex_b9.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlanePropOfAllStrongApprox
import Theorems.hex_56.hex_76.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_iota_adelic
import Theorems.hex_12.hex_68.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_frame_embedding_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology Sa2 Matrix
  GlobalTheory.CompanionTheory.StrongApproxSub
open Formalism.UG (UJ bc)
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {K : Matrix (Fin 2) (Fin 2) E} {a : E}
  {V : Matrix (Fin M) (Fin 2) E} {P : Matrix (Fin 2) (Fin M) E}
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
theorem _root_.solution (h : IsFrame (σ : E →+* E) J K a V P) {γ : HA (AF F) σ K}
    (hγ : γ ∈ SURat σ K) : iota h γ ∈ SURat σ J := by
  refine ⟨iota_adelic h hγ.1, ?_⟩
  obtain ⟨u, hu, e⟩ : (γ : HR (AF F) σ K).1 ∈ (UJ (σ : E →+* E) K).map (bc (inclR (F := F) (E := E) (AF F))) := hγ.2
  change (iota h γ : HR (AF F) σ J).1 ∈ (UJ (σ : E →+* E) J).map (bc (inclR (F := F) (E := E) (AF F)))
  refine ⟨(uHom h ⟨u, hu⟩).1, (uHom h ⟨u, hu⟩).2, Units.ext ?_⟩
  have e' : ((γ : HR (AF F) σ K).1 : Matrix (Fin 2) (Fin 2) (AF F ⊗[F] E)) =
      (u : Matrix (Fin 2) (Fin 2) E).map (inclR (F := F) (E := E) (AF F)) := by
    rw [← e]; rfl
  change (emb0 V P (u : Matrix (Fin 2) (Fin 2) E)).map (inclR (F := F) (E := E) (AF F)) =
    emb0 (V.map (inclR (F := F) (E := E) (AF F))) (P.map (inclR (F := F) (E := E) (AF F)))
      ((γ : HR (AF F) σ K).1 : Matrix (Fin 2) (Fin 2) (AF F ⊗[F] E))
  rw [e']
  exact frame_embedding_map _ _ _ _
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
