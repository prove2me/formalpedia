-- Prove2me | solution 1 for QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter.field_sep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T09:11:23.190347+00:00
-- url     : https://prove2.me/submissions/d6c902b6-7e42-4b82-8ddd-b8252d3eb7c4

import Definitions.hex_4e.hex_6c.Def_QEC_Coding_BitTuring_UnaryPrefixProjection
import Definitions.hex_97.hex_4c.Def_QEC_Coding_BitTuring_FixedLiteral
import Definitions.hex_2e.hex_e3.Def_QEC_Coding_BitTuring_UnaryFieldProjection
import Definitions.hex_d1.hex_56.Def_QEC_Coding_BitTuring_UnaryFourFieldRowsFilter

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter
open QEC.Coding.BitTuring Turing StateTransition
variable (P:Machine)
namespace QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter
theorem _root_.solution (hio:P.input≠P.output) (k:Fin 4) (f:Bool) (h:Option Bool)
 (I O H C B:List Bool):
 TM2.step (program P) (cfg P ⟨5+k.val,by omega⟩ f h I (false::O) H C B)=
 some (cfg P ⟨6+k.val,by omega⟩ f (some false) I O H (if f then C else false::C) B):=by
 fin_cases k <;> cases f
 all_goals simp [TM2.step,program,cfg,setHead,TM2.stepAux,DrainInput.tapes,Ne.symm hio,TM2.Cfg.mk.injEq]
 all_goals funext j;cases j with
 |inl j=>by_cases hi:j=P.input <;>by_cases ho:j=P.output <;>simp_all [Function.update,eq_comm]
 |inr j=>fin_cases j <;>simp [Function.update]
end QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter
