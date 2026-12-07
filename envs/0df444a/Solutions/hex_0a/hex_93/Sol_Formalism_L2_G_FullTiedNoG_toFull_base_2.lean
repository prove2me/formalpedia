-- Prove2me | solution 2 for Formalism.L2.G.FullTiedNoG.toFull_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:19:00.479972+00:00
-- url     : https://prove2.me/submissions/426a164b-fb1b-48df-9c9c-1d99e3b8324e

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_24.hex_2c.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrH
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
  (g' : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) → GAtP (D.what₂.places.resChar w))
  (hd' : ∀ u w h, (g' u w h).d = Module.finrank ℂ (D.mem u).A.Mu0)
open Formalism.L2.Herm
theorem solution {D : D7} (X : FullTiedNoG D) (g : GTied D X.base) : (X.toFull g).base = X.base := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
